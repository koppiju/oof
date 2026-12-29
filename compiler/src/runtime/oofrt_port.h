/* The interface between the runtime and its environment (design of liboof §7): everything the runtime needs of the
 * system. The runtime uses only these declarations (and C11 atomics); they are implemented in oofrt_port_posix.c for
 * Linux and macOS and in oofrt_port_windows.c for Windows. Another environment (a board without an OS) supplies a file
 * of its own: `OOFPORT_TLS` may be empty on a target without threads, and the thread functions may fail. */
#ifndef OOFRT_PORT_H
#define OOFRT_PORT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* the storage class of thread-local variables: the runtime's per-thread state and the `@tls` globals of
 * programs */
#define OOFPORT_TLS _Thread_local

/* The alignment malloc gives every block of at least that many bytes. C only promises `max_align_t`, which is 8
 * where `long double` is `double` (Apple silicon); Apple's malloc aligns every block to 16 bytes regardless. */
#if defined(__APPLE__)
#define OOFPORT_MALLOC_ALIGN 16
#else
#define OOFPORT_MALLOC_ALIGN _Alignof(max_align_t)
#endif

/* heap blocks aligned for every type the compiler generates (16 bytes); NULL when no memory is left */
void *oofport_alloc(size_t size);
void *oofport_zalloc(size_t size);
void *oofport_realloc(void *p, size_t size);
void oofport_free(void *p);
/* `size` bytes of zeroed memory that is backed by pages only where it is written (the metadata table, whose
 * address range is far larger than what a program touches); NULL when no address space is left. A port without
 * virtual memory may return ordinary zeroed memory. */
void *oofport_map_zeroed(size_t size);
/* returns a mapping of oofport_map_zeroed of `size` bytes */
void oofport_unmap(void *p, size_t size);
/* best-effort output of panic messages (standard error) */
void oofport_panic_write(const char *bytes, size_t len);
_Noreturn void oofport_abort(void);
/* threads: a handle fits into a uintptr_t; 0 on success. `stack` is the stack the frames of the program need on
 * the thread (0: unknown, the system's default size); the port adds what the thread needs besides them */
int oofport_thread_start(uintptr_t *thread, void *(*run)(void *), void *arg, size_t stack);
int oofport_thread_join(uintptr_t thread);
/* the thread is never joined: its resources are released when it ends (the threads of executors) */
int oofport_thread_detach(uintptr_t thread);
void oofport_thread_yield(void);
/* the low end and the size of the running thread's stack; false if the system does not tell (the stack checks
 * then pass, and only a guard page protects the stack) */
bool oofport_stack_extent(uintptr_t *low, size_t *size);
/* blocks while `*addr == expected` until a wake on `addr`, at most `timeout_ns` (0: no limit), or spuriously;
 * wakes one or all waiters */
void oofport_wait(uint32_t *addr, uint32_t expected, uint64_t timeout_ns);
void oofport_wake(uint32_t *addr, bool all);

#endif
