/* The part of the runner of test runs (oofrt_probe.c, which includes it) for Linux, macOS and the other Unix systems: children
 * are forked. */

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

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
    size_t end = job->count;
    if (job->fresh) {
        int null_fd = open("/dev/null", O_WRONLY);
        if (null_fd >= 0) {
            dup2(null_fd, 1);
            close(null_fd);
        }
        job->setup(job->argc, job->argv);
        end = first + 1;
    }
    for (size_t i = first; i < end; i++) {
        uint64_t now = oofrt_probe_now_ms();
        if (now >= job->deadline_ms) {
            break;
        }
        uint64_t args[OOFRT_PROBE_MAX_ARITY];
        oofrt_probe_args(job, i, args);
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

/* The setup runs once for all children, unless each has its own: the probed functions change no global. */
static void oofrt_probe_prepare(const oofrt_probe_job *job) {
    if (!job->fresh) {
        job->setup(job->argc, job->argv);
    }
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
    oofrt_probe_end end = WIFEXITED(status) && WEXITSTATUS(status) == 0 ? OOFRT_PROBE_DONE
                          : WIFSIGNALED(status) && WTERMSIG(status) == SIGALRM ? OOFRT_PROBE_TIMEOUT
                                                                               : OOFRT_PROBE_FAILED;
    return oofrt_probe_records(job, first, passes, end, text, len);
}
