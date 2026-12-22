/* The part of the SAL port `posix` that the runtime itself stands on (interface: oofrt_port_posix.h) (design of liboof §7, step 1): the heap, the
 * panic output, threads, and waiting on an address. It is included by oofrt.c, so it is part of every program;
 * the oof modules `sal.heap`, `sal.rt`, `sal.thread` and `sal.sync` of the port call the same functions
 * (liboof/sal/ports/posix/sys.oof). A port for another environment provides these functions instead; the rest of the
 * runtime only uses them and the C11 atomics.
 *
 * Nothing here needs initialization: a program that uses none of it starts without any setup. */

#include <limits.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#if defined(__linux__)
#include <linux/futex.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
/* declared here as well: <unistd.h> declares it only with _DEFAULT_SOURCE, which a header included before the
 * runtime (with `-include`) may have prevented */
extern long syscall(long number, ...);
#elif defined(__APPLE__)
#if defined(__has_include)
#if __has_include(<os/os_sync_wait_on_address.h>)
#include <os/os_sync_wait_on_address.h>
#define OOFPORT_HAVE_OS_SYNC 1
#endif
#endif
/* the waiting primitive of macOS before os_sync_wait_on_address (macOS 14.4), available since macOS 10.12 */
extern int __ulock_wait(uint32_t operation, void *addr, uint64_t value, uint32_t timeout_us);
extern int __ulock_wake(uint32_t operation, void *addr, uint64_t wake_value);
#define OOFPORT_UL_COMPARE_AND_WAIT 1u
#define OOFPORT_ULF_WAKE_ALL 0x100u
#define OOFPORT_ULF_NO_ERRNO 0x1000000u
#endif

/* ---- heap -------------------------------------------------------------------------------------------------- */

void *oofport_alloc(size_t size) { return malloc(size ? size : 1); }

void *oofport_zalloc(size_t size) { return calloc(1, size ? size : 1); }

void *oofport_realloc(void *p, size_t size) { return realloc(p, size ? size : 1); }

void oofport_free(void *p) { free(p); }

void *oofport_map_zeroed(size_t size) {
    void *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) {
        return NULL;
    }
#ifdef MADV_NOHUGEPAGE
    /* by small pages: the table is sparse, a huge page would back mostly untouched cells */
    madvise(p, size, MADV_NOHUGEPAGE);
#endif
    return p;
}

void oofport_unmap(void *p, size_t size) { munmap(p, size); }

/* ---- panic output and ending the program ------------------------------------------------------------------ */

void oofport_panic_write(const char *bytes, size_t len) {
    while (len > 0) {
        ssize_t n = write(2, bytes, len);
        if (n <= 0) {
            return;
        }
        bytes += n;
        len -= (size_t)n;
    }
}

/* With `OOF_NO_CORE_DUMP` set (the test harnesses and `oofc test` set it for programs that may panic), the process
 * is made non-dumpable before it aborts: the kernel then neither writes a core file nor starts the system's dump
 * handler, even where the inherited core size limit cannot be set to the 1 byte that skips the handler. */
_Noreturn void oofport_abort(void) {
#if defined(__linux__)
    if (getenv("OOF_NO_CORE_DUMP") != NULL) {
        prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
    }
#endif
    abort();
}

/* ---- threads ----------------------------------------------------------------------------------------------- */

_Static_assert(sizeof(pthread_t) <= sizeof(uintptr_t), "a thread handle fits into uintptr_t");

/* what a thread needs on its stack besides the frames of the program: thread-local storage, the thread descriptor
 * and the frames of the C library below the thread's start function */
#define OOFPORT_THREAD_OVERHEAD ((size_t)16 * 1024)
/* the smallest thread stack, where the system's headers do not say (POSIX makes the constant optional) */
#ifndef PTHREAD_STACK_MIN
#define PTHREAD_STACK_MIN ((size_t)16 * 1024)
#endif

int oofport_thread_start(uintptr_t *thread, void *(*run)(void *), void *arg, size_t stack) {
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    if (stack) {
        long pagesize = sysconf(_SC_PAGESIZE);
        size_t page = pagesize > 0 ? (size_t)pagesize : 4096;
        size_t size = stack + OOFPORT_THREAD_OVERHEAD;
        size = size < (size_t)PTHREAD_STACK_MIN ? (size_t)PTHREAD_STACK_MIN : size;
        /* a size the system refuses leaves the default */
        pthread_attr_setstacksize(&attr, (size + page - 1) / page * page);
    }
    pthread_t t;
    int failed = pthread_create(&t, &attr, run, arg);
    pthread_attr_destroy(&attr);
    if (failed) {
        return -1;
    }
    memcpy(thread, &t, sizeof t);
    return 0;
}

int oofport_thread_join(uintptr_t thread) {
    pthread_t t;
    memcpy(&t, &thread, sizeof t);
    return pthread_join(t, NULL) == 0 ? 0 : -1;
}

int oofport_thread_detach(uintptr_t thread) {
    pthread_t t;
    memcpy(&t, &thread, sizeof t);
    return pthread_detach(t) == 0 ? 0 : -1;
}

void oofport_thread_yield(void) { sched_yield(); }

/* ---- the extent of a thread's stack ----------------------------------------------------------------------- */

/* The functions that tell are extensions of the C libraries (Linux: `pthread_getattr_np`, macOS:
 * `pthread_get_stackaddr_np`, which returns the high end); they are declared here because the headers declare them
 * only on request (feature macros that would have to precede every include, also forced ones). */
#if defined(__linux__)
extern int pthread_getattr_np(pthread_t thread, pthread_attr_t *attr);
extern int pthread_attr_getstack(const pthread_attr_t *attr, void **addr, size_t *size);
#elif defined(__APPLE__)
extern void *pthread_get_stackaddr_np(pthread_t thread);
extern size_t pthread_get_stacksize_np(pthread_t thread);
#endif

bool oofport_stack_extent(uintptr_t *low, size_t *size) {
#if defined(__linux__)
    pthread_attr_t attr;
    void *addr;
    if (pthread_getattr_np(pthread_self(), &attr) != 0) {
        return false;
    }
    bool ok = pthread_attr_getstack(&attr, &addr, size) == 0;
    pthread_attr_destroy(&attr);
    *low = (uintptr_t)addr;
    return ok;
#elif defined(__APPLE__)
    *size = pthread_get_stacksize_np(pthread_self());
    *low = (uintptr_t)pthread_get_stackaddr_np(pthread_self()) - *size;
    return *size != 0;
#else
    (void)low;
    (void)size;
    return false;
#endif
}

/* ---- waiting on an address --------------------------------------------------------------------------------- */

/* Blocks while `*addr == expected`, until a wake on `addr`, at most `timeout_ns` nanoseconds (0: no limit), or
 * spuriously: the caller re-checks its condition. Linux: futex; macOS: os_sync_wait_on_address where available,
 * else __ulock_wait; elsewhere a yield. */
void oofport_wait(uint32_t *addr, uint32_t expected, uint64_t timeout_ns) {
#if defined(__linux__)
    struct timespec limit = {(time_t)(timeout_ns / 1000000000), (long)(timeout_ns % 1000000000)};
    syscall(SYS_futex, addr, FUTEX_WAIT_PRIVATE, expected, timeout_ns ? &limit : NULL, NULL, 0);
#elif defined(__APPLE__)
#if defined(OOFPORT_HAVE_OS_SYNC)
    if (__builtin_available(macOS 14.4, *)) {
        if (timeout_ns) {
            os_sync_wait_on_address_with_timeout(addr, expected, sizeof *addr, OS_SYNC_WAIT_ON_ADDRESS_NONE,
                                                 OS_CLOCK_MACH_ABSOLUTE_TIME, timeout_ns);
        } else {
            os_sync_wait_on_address(addr, expected, sizeof *addr, OS_SYNC_WAIT_ON_ADDRESS_NONE);
        }
        return;
    }
#endif
    uint64_t us = timeout_ns / 1000;
    __ulock_wait(OOFPORT_UL_COMPARE_AND_WAIT | OOFPORT_ULF_NO_ERRNO, addr, expected,
                 timeout_ns ? (uint32_t)(us > 0xffffffffu ? 0xffffffffu : (us ? us : 1)) : 0);
#else
    (void)addr;
    (void)expected;
    (void)timeout_ns;
    sched_yield();
#endif
}

/* Wakes the threads waiting on `addr`: one if `all` is false, all of them otherwise. */
void oofport_wake(uint32_t *addr, bool all) {
#if defined(__linux__)
    syscall(SYS_futex, addr, FUTEX_WAKE_PRIVATE, all ? 0x7fffffff : 1, NULL, NULL, 0);
#elif defined(__APPLE__)
#if defined(OOFPORT_HAVE_OS_SYNC)
    if (__builtin_available(macOS 14.4, *)) {
        if (all) {
            os_sync_wake_by_address_all(addr, sizeof *addr, OS_SYNC_WAKE_BY_ADDRESS_NONE);
        } else {
            os_sync_wake_by_address_any(addr, sizeof *addr, OS_SYNC_WAKE_BY_ADDRESS_NONE);
        }
        return;
    }
#endif
    __ulock_wake(OOFPORT_UL_COMPARE_AND_WAIT | OOFPORT_ULF_NO_ERRNO | (all ? OOFPORT_ULF_WAKE_ALL : 0), addr, 0);
#else
    (void)addr;
    (void)all;
#endif
}
