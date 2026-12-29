/* The part of the SAL port that the runtime itself stands on (interface: oofrt_port.h) for Windows 10 and later: the
 * heap, the panic output, threads, and waiting on an address. It is included by oofrt.c, so it is part of every
 * program. The counterpart for Linux and macOS is oofrt_port_posix.c. */

#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>

#include <fcntl.h>
#include <io.h>
#include <process.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- heap -------------------------------------------------------------------------------------------------- */

void *oofport_alloc(size_t size) { return malloc(size ? size : 1); }

void *oofport_zalloc(size_t size) { return calloc(1, size ? size : 1); }

void *oofport_realloc(void *p, size_t size) { return realloc(p, size ? size : 1); }

void oofport_free(void *p) { free(p); }

/* Windows does not back reserved memory by itself where it is first used: `oofport_commit_on_use` does so. The mappings
 * are recognized by the protection they are reserved with, which no other memory of a program has (stacks and heaps are
 * reserved for writing). */
#define OOFPORT_MAPPING_MARK PAGE_READONLY
/* the memory committed at a time */
#define OOFPORT_COMMIT_STEP ((uintptr_t)64 * 1024)

/* Commits the part of a mapping of `oofport_map_zeroed` that an access has just failed in, and repeats the access. Every
 * other fault is left to the system. */
static LONG CALLBACK oofport_commit_on_use(EXCEPTION_POINTERS *fault) {
    const EXCEPTION_RECORD *record = fault->ExceptionRecord;
    if (record->ExceptionCode != EXCEPTION_ACCESS_VIOLATION || record->NumberParameters < 2) {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    uintptr_t at = (uintptr_t)record->ExceptionInformation[1];
    MEMORY_BASIC_INFORMATION memory;
    if (!VirtualQuery((void *)at, &memory, sizeof memory) || memory.AllocationProtect != OOFPORT_MAPPING_MARK
        || memory.Type != MEM_PRIVATE) {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    if (memory.State == MEM_COMMIT && memory.Protect == PAGE_READWRITE) {
        return EXCEPTION_CONTINUE_EXECUTION; /* another thread was faster */
    }
    if (memory.State != MEM_RESERVE) {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    /* the step around the address, within the pages that are still reserved */
    uintptr_t low = at / OOFPORT_COMMIT_STEP * OOFPORT_COMMIT_STEP, high = low + OOFPORT_COMMIT_STEP;
    uintptr_t start = (uintptr_t)memory.BaseAddress, end = start + memory.RegionSize;
    low = low < start ? start : low;
    high = high > end ? end : high;
    return VirtualAlloc((void *)low, high - low, MEM_COMMIT, PAGE_READWRITE) ? EXCEPTION_CONTINUE_EXECUTION
                                                                            : EXCEPTION_CONTINUE_SEARCH;
}

void *oofport_map_zeroed(size_t size) {
    static INIT_ONCE once = INIT_ONCE_STATIC_INIT;
    BOOL first = FALSE;
    if (InitOnceBeginInitialize(&once, 0, &first, NULL) && first) {
        AddVectoredExceptionHandler(1, oofport_commit_on_use);
        InitOnceComplete(&once, 0, NULL);
    }
    return VirtualAlloc(NULL, size, MEM_RESERVE, OOFPORT_MAPPING_MARK);
}

void oofport_unmap(void *p, size_t size) {
    (void)size;
    VirtualFree(p, 0, MEM_RELEASE);
}

/* ---- the standard streams ---------------------------------------------------------------------------------- */

static UINT oofport_console_code_page;

static void oofport_restore_console(void) {
    if (oofport_console_code_page) {
        SetConsoleOutputCP(oofport_console_code_page);
        oofport_console_code_page = 0;
    }
}

/* Programs write the bytes they are given: no translation of line ends, and text is UTF-8 (the code page of the console is
 * restored at the end, since it belongs to the console, not to the program). */
__attribute__((constructor)) static void oofport_streams_init(void) {
    for (int fd = 0; fd <= 2; fd++) {
        _setmode(fd, _O_BINARY);
    }
    UINT page = GetConsoleOutputCP();
    if (page && page != CP_UTF8 && SetConsoleOutputCP(CP_UTF8)) {
        oofport_console_code_page = page;
        atexit(oofport_restore_console);
    }
}

/* ---- panic output and ending the program ------------------------------------------------------------------ */

void oofport_panic_write(const char *bytes, size_t len) {
    HANDLE err = GetStdHandle(STD_ERROR_HANDLE);
    while (len > 0) {
        DWORD n = 0;
        if (!WriteFile(err, bytes, len > 0x10000000 ? 0x10000000 : (DWORD)len, &n, NULL) || n == 0) {
            return;
        }
        bytes += n;
        len -= n;
    }
}

/* The exit code of a program that panicked: the one a shell on Linux and macOS shows for an aborted program (128 plus the
 * number of SIGABRT). */
#define OOFPORT_ABORTED 134

/* Ends the process at once, like `abort` on the other systems: no exit handlers, and no dialog of the C library. */
_Noreturn void oofport_abort(void) {
    oofport_restore_console();
    TerminateProcess(GetCurrentProcess(), OOFPORT_ABORTED);
    __builtin_trap();
}

/* ---- threads ----------------------------------------------------------------------------------------------- */

/* what a thread needs on its stack besides the frames of the program: the frames of the system below the thread's start
 * function, and the pages at the low end that stay unusable (`OOFPORT_STACK_GUARD`) */
#define OOFPORT_THREAD_OVERHEAD ((size_t)64 * 1024)

/* the start of a thread */
typedef struct {
    void *(*run)(void *);
    void *arg;
} oofport_start;

static unsigned __stdcall oofport_thread_main(void *p) {
    oofport_start start = *(oofport_start *)p;
    free(p);
    start.run(start.arg);
    return 0;
}

int oofport_thread_start(uintptr_t *thread, void *(*run)(void *), void *arg, size_t stack) {
    oofport_start *start = malloc(sizeof *start);
    if (!start) {
        return -1;
    }
    *start = (oofport_start){run, arg};
    size_t size = stack ? stack + OOFPORT_THREAD_OVERHEAD : 0;
    /* a size the function cannot take leaves the default */
    unsigned reserve = size > 0x7fffffff ? 0 : (unsigned)size;
    uintptr_t handle = _beginthreadex(NULL, reserve, oofport_thread_main, start, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
    if (!handle) {
        free(start);
        return -1;
    }
    *thread = handle;
    return 0;
}

int oofport_thread_join(uintptr_t thread) {
    if (WaitForSingleObject((HANDLE)thread, INFINITE) != WAIT_OBJECT_0) {
        return -1;
    }
    return CloseHandle((HANDLE)thread) ? 0 : -1;
}

int oofport_thread_detach(uintptr_t thread) { return CloseHandle((HANDLE)thread) ? 0 : -1; }

void oofport_thread_yield(void) { SwitchToThread(); }

/* The low end of a stack that a program never gets: the system keeps the last page unmapped and moves guard pages in front
 * of the used part, which must stay above it. */
#define OOFPORT_STACK_GUARD ((uintptr_t)16 * 1024)

bool oofport_stack_extent(uintptr_t *low, size_t *size) {
    ULONG_PTR start, end;
    GetCurrentThreadStackLimits(&start, &end);
    *low = (uintptr_t)start + OOFPORT_STACK_GUARD;
    *size = (size_t)(end - *low);
    return true;
}

/* ---- waiting on an address --------------------------------------------------------------------------------- */

void oofport_wait(uint32_t *addr, uint32_t expected, uint64_t timeout_ns) {
    DWORD ms = INFINITE;
    if (timeout_ns) {
        uint64_t rounded = timeout_ns / 1000000 + (timeout_ns % 1000000 != 0);
        ms = rounded >= INFINITE ? INFINITE - 1 : (DWORD)rounded;
    }
    WaitOnAddress(addr, &expected, sizeof *addr, ms);
}

void oofport_wake(uint32_t *addr, bool all) {
    if (all) {
        WakeByAddressAll(addr);
    } else {
        WakeByAddressSingle(addr);
    }
}
