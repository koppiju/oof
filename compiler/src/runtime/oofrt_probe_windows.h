/* The part of the runner of test runs (oofrt_probe.c, which includes it) for Windows: a child is the same executable started
 * again with the same arguments. The variable OOFRT_PROBE_CHILD tells it what to do: `<first input> <rest of the budget in ms>
 * <handle of the pipe for the calls that returned>`. */

#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>

#define OOFRT_PROBE_CHILD L"OOFRT_PROBE_CHILD"
/* the exit code of a child whose call was stopped after its time */
#define OOFRT_PROBE_TIMED_OUT 142

static uint64_t oofrt_probe_now_ms(void) { return GetTickCount64(); }

static VOID CALLBACK oofrt_probe_stop(PVOID arg, BOOLEAN fired) {
    (void)arg;
    (void)fired;
    TerminateProcess(GetCurrentProcess(), OOFRT_PROBE_TIMED_OUT);
}

/* The child: sets the program up and runs the inputs from `first` on, writing one byte to `pass` per call that returned; exits
 * when the inputs or the budget are used up (a failing call ends it before). */
_Noreturn static void oofrt_probe_child(const oofrt_probe_job *job, size_t first, HANDLE pass) {
    /* no dialog of the system when a call crashes */
    SetErrorMode(SEM_FAILCRITICALERRORS | SEM_NOGPFAULTERRORBOX);
    SetEnvironmentVariableW(OOFRT_PROBE_CHILD, NULL);
    job->setup(job->argc, job->argv);
    size_t end = job->fresh ? first + 1 : job->count;
    for (size_t i = first; i < end; i++) {
        uint64_t now = oofrt_probe_now_ms();
        if (now >= job->deadline_ms) {
            break;
        }
        uint64_t args[OOFRT_PROBE_MAX_ARITY];
        oofrt_probe_args(job, i, args);
        uint64_t left = job->deadline_ms - now, ms = job->timeout_ms < left ? job->timeout_ms : left;
        HANDLE timer = NULL;
        CreateTimerQueueTimer(&timer, NULL, oofrt_probe_stop, NULL, ms > INT32_MAX ? INT32_MAX : (DWORD)ms, 0, WT_EXECUTEONLYONCE);
        job->call(job->probe, args);
        /* waits for the timer if it is just running, which then ends the process */
        DeleteTimerQueueTimer(NULL, timer, INVALID_HANDLE_VALUE);
        DWORD n;
        if (!WriteFile(pass, "p", 1, &n, NULL)) {
            ExitProcess(3);
        }
    }
    /* without exit handlers, like a child elsewhere */
    TerminateProcess(GetCurrentProcess(), 0);
    __builtin_trap();
}

/* In a child, runs its inputs and does not return. */
static void oofrt_probe_prepare(const oofrt_probe_job *job) {
    wchar_t text[96];
    DWORD n = GetEnvironmentVariableW(OOFRT_PROBE_CHILD, text, 96);
    unsigned long long first, budget, pass;
    if (n == 0 || n >= 96 || swscanf(text, L"%llu %llu %llu", &first, &budget, &pass) != 3) {
        return;
    }
    oofrt_probe_job own = *job;
    own.deadline_ms = oofrt_probe_now_ms() + budget;
    oofrt_probe_child(&own, (size_t)first, (HANDLE)(uintptr_t)pass);
}

/* a pipe read in a thread of its own: the bytes read, and the first of them in `text` (`cap` bytes at most) */
typedef struct {
    HANDLE pipe;
    char *text;
    size_t cap, kept, total;
} oofrt_probe_reader;

static DWORD WINAPI oofrt_probe_read(void *arg) {
    oofrt_probe_reader *r = arg;
    char buf[512];
    DWORD n;
    /* (a write of 0 bytes is not the end) */
    while (ReadFile(r->pipe, buf, sizeof buf, &n, NULL)) {
        size_t keep = r->cap - r->kept < n ? r->cap - r->kept : n;
        if (keep) {
            memcpy(r->text + r->kept, buf, keep);
        }
        r->kept += keep;
        r->total += n;
    }
    return 0;
}

/* Starts this executable again with the same arguments and the standard error `err`; both handles are inherited. */
static BOOL oofrt_probe_start(HANDLE err, HANDLE *process) {
    static wchar_t exe[32768];
    if (!GetModuleFileNameW(NULL, exe, 32768)) {
        return FALSE;
    }
    wchar_t *line = _wcsdup(GetCommandLineW()); /* the system may write into it */
    SECURITY_ATTRIBUTES inherited = {sizeof inherited, NULL, TRUE};
    HANDLE null = CreateFileW(L"NUL", GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, &inherited, OPEN_EXISTING, 0, NULL);
    STARTUPINFOW info = {.cb = sizeof info, .dwFlags = STARTF_USESTDHANDLES, .hStdInput = null, .hStdOutput = null, .hStdError = err};
    PROCESS_INFORMATION started;
    BOOL ok = line && CreateProcessW(exe, line, NULL, NULL, TRUE, 0, NULL, NULL, &info, &started);
    free(line);
    CloseHandle(null);
    if (ok) {
        CloseHandle(started.hThread);
        *process = started.hProcess;
    }
    return ok;
}

/* runs the inputs from `first` on in a child and writes their records; returns the index of the next input to run,
 * `job->count` when the inputs or the budget are used up, or `(size_t)-1` if no child could be started */
static size_t oofrt_probe_batch(const oofrt_probe_job *job, size_t first) {
    HANDLE pass[2], err[2], process = NULL;
    if (!CreatePipe(&pass[0], &pass[1], NULL, 0)) {
        return (size_t)-1;
    }
    if (!CreatePipe(&err[0], &err[1], NULL, 0)) {
        CloseHandle(pass[0]);
        CloseHandle(pass[1]);
        return (size_t)-1;
    }
    SetHandleInformation(pass[1], HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT);
    SetHandleInformation(err[1], HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT);
    uint64_t now = oofrt_probe_now_ms(), budget = job->deadline_ms > now ? job->deadline_ms - now : 0;
    wchar_t text[96];
    swprintf(text, 96, L"%llu %llu %llu", (unsigned long long)first, (unsigned long long)budget, (unsigned long long)(uintptr_t)pass[1]);
    SetEnvironmentVariableW(OOFRT_PROBE_CHILD, text);
    BOOL ok = oofrt_probe_start(err[1], &process);
    SetEnvironmentVariableW(OOFRT_PROBE_CHILD, NULL);
    CloseHandle(pass[1]);
    CloseHandle(err[1]);
    size_t next = (size_t)-1;
    if (ok) {
        char out[OOFRT_PROBE_MAX_OUTPUT];
        oofrt_probe_reader errors = {err[0], out, sizeof out, 0, 0}, passes = {pass[0], NULL, 0, 0, 0};
        HANDLE thread = CreateThread(NULL, 0, oofrt_probe_read, &errors, 0, NULL);
        oofrt_probe_read(&passes);
        if (thread) {
            WaitForSingleObject(thread, INFINITE);
            CloseHandle(thread);
        }
        DWORD status = 1;
        WaitForSingleObject(process, INFINITE);
        GetExitCodeProcess(process, &status);
        CloseHandle(process);
        oofrt_probe_end end = status == 0 ? OOFRT_PROBE_DONE : status == OOFRT_PROBE_TIMED_OUT ? OOFRT_PROBE_TIMEOUT : OOFRT_PROBE_FAILED;
        next = oofrt_probe_records(job, first, passes.total, end, out, errors.kept);
    }
    CloseHandle(pass[0]);
    CloseHandle(err[0]);
    return next;
}
