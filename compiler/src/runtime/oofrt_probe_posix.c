/* The runner of the test runs of preconditions (`oofc --report=panics`, book: items/capabilities.md, "Test runs of
 * preconditions"). The compiler builds a probe executable whose C `main` calls `oofrt_probe_main` with two
 * generated functions: one that sets the program up like its `main` would (entry hooks, globals), and one that calls
 * a probed oof function (by its number) for one input. This file is compiled only into such executables.
 *
 * Command line: `<exe> <probe> <arity> <timeout-ms> <budget-ms> <values...>`: the values are the inputs, `arity`
 * values each, as the decimal bit patterns of 64-bit words (the generated call converts each to its parameter type).
 *
 * The probed functions are pure: they change no global and do no I/O, so the order of the calls does not matter
 * and one process may run many inputs. The setup runs once, in this process; a child process then runs the inputs
 * one after another and reports each call that returned through a pipe. When a call panics (or is stopped after
 * `timeout-ms`), the child ends; this process records the input and starts a new child at the next one. A process
 * is forked per failing input, not per input. No input is started once `budget-ms` have passed since the start.
 *
 * For each input that ran, one record is written to standard output, in the order of the inputs:
 *
 *     <status> <length>\n<length bytes: what the run wrote to standard error>
 *
 * with the status `pass` (the call returned), `panic` (the run panicked: the bytes are the runtime's panic message),
 * `timeout` (stopped after `timeout-ms`) or `crash` (ended otherwise). */

#if !defined(__APPLE__)
#define _DEFAULT_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#endif

#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* the inputs of one probe are at most this many words */
#define OOFRT_PROBE_MAX_ARITY 16
/* at most this much of what a failing run writes to standard error is kept */
#define OOFRT_PROBE_MAX_OUTPUT 4096

/* sets the program up: entry hooks, globals */
typedef void (*oofrt_probe_setup)(int argc, char **argv);
/* calls the probed function `probe` for the input `args` */
typedef void (*oofrt_probe_call)(uint32_t probe, const uint64_t *args);

/* the inputs of one probe and how long they may run */
typedef struct {
    oofrt_probe_call call;
    uint32_t probe;
    int arity;
    char **values;
    size_t count;
    uint64_t timeout_ms;
    uint64_t deadline_ms;
} oofrt_probe_job;

static uint64_t oofrt_probe_now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000u + (uint64_t)t.tv_nsec / 1000000u;
}

/* ends a child on a fatal signal without a core dump: a core dump handler of the system (such as
 * systemd-coredump, which ignores RLIMIT_CORE) would cost a quarter of a second per panic */
static void oofrt_probe_fatal(int sig) { _exit(128 + sig); }

/* arms (or, with 0, disarms) the timer that stops a run */
static void oofrt_probe_timer(uint64_t ms) {
    struct itimerval timer = {{0, 0}, {(time_t)(ms / 1000u), (suseconds_t)(ms % 1000u) * 1000}};
    setitimer(ITIMER_REAL, &timer, NULL);
}

/* the child: runs the inputs from `first` on, writing one byte to `pass_fd` per call that returned; exits when the
 * inputs or the budget are used up (a failing call ends it before) */
_Noreturn static void oofrt_probe_child(const oofrt_probe_job *job, size_t first, int pass_fd, int err_fd) {
    struct rlimit no_core = {0, 0};
    setrlimit(RLIMIT_CORE, &no_core);
    const int fatal[] = {SIGABRT, SIGSEGV, SIGBUS, SIGFPE, SIGILL, SIGTRAP};
    for (size_t i = 0; i < sizeof fatal / sizeof fatal[0]; i++) {
        signal(fatal[i], oofrt_probe_fatal);
    }
    signal(SIGALRM, SIG_DFL);
    dup2(err_fd, 2);
    close(err_fd);
    for (size_t i = first; i < job->count; i++) {
        uint64_t now = oofrt_probe_now_ms();
        if (now >= job->deadline_ms) {
            break;
        }
        uint64_t args[OOFRT_PROBE_MAX_ARITY];
        for (int k = 0; k < job->arity; k++) {
            args[k] = strtoull(job->values[i * (size_t)job->arity + (size_t)k], NULL, 10);
        }
        uint64_t left = job->deadline_ms - now;
        oofrt_probe_timer(job->timeout_ms < left ? job->timeout_ms : left);
        job->call(job->probe, args);
        oofrt_probe_timer(0);
        if (write(pass_fd, "p", 1) != 1) {
            _exit(3);
        }
    }
    _exit(0);
}

/* reads the two pipes of a child until both are closed: the number of passing calls, and up to `cap` bytes of its
 * standard error into `text` (`*len`) */
static size_t oofrt_probe_drain(int pass_fd, int err_fd, char *text, size_t cap, size_t *len) {
    struct pollfd fds[2] = {{pass_fd, POLLIN, 0}, {err_fd, POLLIN, 0}};
    size_t passes = 0;
    char buf[512];
    int open = 2;
    while (open > 0) {
        if (poll(fds, 2, -1) < 0) {
            continue;
        }
        for (int k = 0; k < 2; k++) {
            if (fds[k].fd < 0 || fds[k].revents == 0) {
                continue;
            }
            ssize_t n = read(fds[k].fd, buf, sizeof buf);
            if (n <= 0) {
                fds[k].fd = -1;
                open--;
            } else if (k == 0) {
                passes += (size_t)n;
            } else {
                size_t keep = cap - *len < (size_t)n ? cap - *len : (size_t)n;
                memcpy(text + *len, buf, keep);
                *len += keep;
            }
        }
    }
    close(pass_fd);
    close(err_fd);
    return passes;
}

/* writes the record of one run */
static void oofrt_probe_record(const char *status, const char *text, size_t len) {
    printf("%s %zu\n", status, len);
    fwrite(text, 1, len, stdout);
}

/* runs the inputs from `first` on in a child and writes their records; returns the index of the next input to run,
 * `job->count` when the inputs or the budget are used up, or `(size_t)-1` if no child could be started */
static size_t oofrt_probe_batch(const oofrt_probe_job *job, size_t first) {
    int pass[2], err[2];
    if (pipe(pass) != 0) {
        return (size_t)-1;
    }
    if (pipe(err) != 0) {
        close(pass[0]);
        close(pass[1]);
        return (size_t)-1;
    }
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0) {
        close(pass[0]);
        close(pass[1]);
        close(err[0]);
        close(err[1]);
        return (size_t)-1;
    }
    if (pid == 0) {
        close(pass[0]);
        close(err[0]);
        oofrt_probe_child(job, first, pass[1], err[1]);
    }
    close(pass[1]);
    close(err[1]);
    char text[OOFRT_PROBE_MAX_OUTPUT];
    size_t len = 0;
    size_t passes = oofrt_probe_drain(pass[0], err[0], text, sizeof text, &len);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
    }
    for (size_t i = 0; i < passes; i++) {
        oofrt_probe_record("pass", "", 0);
    }
    size_t failed = first + passes;
    if ((WIFEXITED(status) && WEXITSTATUS(status) == 0) || failed >= job->count) {
        /* every input ran, or the budget is used up */
        return job->count;
    }
    const char *verdict = "crash";
    if (len >= 5 && memcmp(text, "panic", 5) == 0) {
        verdict = "panic";
    } else if (WIFSIGNALED(status) && WTERMSIG(status) == SIGALRM) {
        verdict = "timeout";
    }
    oofrt_probe_record(verdict, text, len);
    return failed + 1;
}

int oofrt_probe_main(int argc, char **argv, oofrt_probe_setup setup, oofrt_probe_call call) {
    if (argc < 5) {
        return 2;
    }
    int arity = atoi(argv[2]);
    if (arity < 1 || arity > OOFRT_PROBE_MAX_ARITY || (argc - 5) % arity != 0) {
        return 2;
    }
    uint64_t start = oofrt_probe_now_ms();
    oofrt_probe_job job = {
        .call = call,
        .probe = (uint32_t)strtoul(argv[1], NULL, 10),
        .arity = arity,
        .values = argv + 5,
        .count = (size_t)(argc - 5) / (size_t)arity,
        .timeout_ms = strtoull(argv[3], NULL, 10),
        .deadline_ms = start + strtoull(argv[4], NULL, 10),
    };
    /* once for all children: the probed functions change no global */
    setup(argc, argv);
    size_t next = 0;
    while (next < job.count && oofrt_probe_now_ms() < job.deadline_ms) {
        next = oofrt_probe_batch(&job, next);
        if (next == (size_t)-1) {
            return 1;
        }
    }
    fflush(stdout);
    return 0;
}
