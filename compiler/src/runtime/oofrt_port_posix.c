/* The part of the SAL port `posix` that the runtime itself stands on (interface: oofrt_port_posix.h) (design of liboof §7, step 1): the heap, the
 * panic output, threads, and waiting on an address. It is included by oofrt.c, so it is part of every program;
 * the oof modules `sal.heap`, `sal.rt`, `sal.thread` and `sal.sync` of the port call the same functions
 * (liboof/sal/posix/sys.oof). A port for another environment provides these functions instead; the rest of the
 * runtime only uses them and the C11 atomics.
 *
 * Nothing here needs initialization: a program that uses none of it starts without any setup. */

#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#if defined(__linux__)
#include <linux/futex.h>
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

_Noreturn void oofport_abort(void) { abort(); }

/* ---- threads ----------------------------------------------------------------------------------------------- */

_Static_assert(sizeof(pthread_t) <= sizeof(uintptr_t), "a thread handle fits into uintptr_t");

int oofport_thread_start(uintptr_t *thread, void *(*run)(void *), void *arg) {
    pthread_t t;
    if (pthread_create(&t, NULL, run, arg) != 0) {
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

void oofport_thread_yield(void) { sched_yield(); }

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
