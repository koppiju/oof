/* The console of Linux and macOS: reading standard input and controlling the terminal (`std.term`). Included by oofrt.c,
 * whose output shares the buffer of standard output. */

#include <poll.h>
#include <signal.h>
#include <sys/ioctl.h>
#include <termios.h>
#include <unistd.h>

/* Reads from standard input, after flushing standard output (so that a prompt is visible). */
int64_t oofrt_console_read(uint8_t *buf, size_t len) {
    fflush(stdout);
    ssize_t n = read(0, buf, len);
    return n < 0 ? -(int64_t)oofrt_error_code(errno) : (int64_t)n;
}


/* ---- terminal control -------------------------------------------------------------------------------------- */

/* The state of raw mode: the mode to restore, the bytes to write before (`leave`), whether raw mode is on, and the
 * dispositions of the terminating signals replaced while it is. Only one thread may switch raw mode; the signal
 * handlers read the state, which is written completely before `oofrt_term_raw` is set. */
static struct termios oofrt_term_saved;
static uint8_t oofrt_term_leave[OOFRT_TERM_LEAVE_CAP];
static size_t oofrt_term_leave_len;
static volatile sig_atomic_t oofrt_term_raw;
static volatile sig_atomic_t oofrt_term_resized;
static bool oofrt_term_at_exit;

/* the signals that end the program and after which the terminal is restored; SIGWINCH reports a new size */
static const int oofrt_term_signals[] = {SIGHUP, SIGINT, SIGQUIT, SIGTERM};
#define OOFRT_TERM_SIGNALS (sizeof oofrt_term_signals / sizeof oofrt_term_signals[0])
static struct sigaction oofrt_term_old[OOFRT_TERM_SIGNALS];
static struct sigaction oofrt_term_old_winch;

uint8_t oofrt_term_is_terminal(void) { return isatty(0) && isatty(1); }

int64_t oofrt_term_size(uint16_t *cols, uint16_t *rows) {
    struct winsize ws;
    if (ioctl(1, TIOCGWINSZ, &ws) != 0 && ioctl(0, TIOCGWINSZ, &ws) != 0) {
        return -(int64_t)oofrt_error_code(errno);
    }
    *cols = ws.ws_col;
    *rows = ws.ws_row;
    return 0;
}

/* Writes the leave bytes and restores the saved mode, if raw mode is on; safe in a signal handler. */
static void oofrt_term_restore(void) {
    if (!oofrt_term_raw) {
        return;
    }
    oofrt_term_raw = 0;
    const uint8_t *p = oofrt_term_leave;
    size_t left = oofrt_term_leave_len;
    while (left > 0) {
        ssize_t n = write(1, p, left);
        if (n <= 0) {
            break;
        }
        p += n;
        left -= (size_t)n;
    }
    tcsetattr(0, TCSANOW, &oofrt_term_saved);
}

/* At exit: the frame still buffered in standard output comes before the leave bytes. */
static void oofrt_term_restore_at_exit(void) {
    if (oofrt_term_raw) {
        fflush(stdout);
        oofrt_term_restore();
    }
}

/* A terminating signal: restore the terminal, then end the program the way the signal would have. */
static void oofrt_term_on_signal(int sig) {
    oofrt_term_restore();
    signal(sig, SIG_DFL);
    raise(sig);
}

static void oofrt_term_on_winch(int sig) {
    (void)sig;
    oofrt_term_resized = 1;
}

/* Installs the handlers of raw mode: the terminating signals whose disposition is the default one, and SIGWINCH,
 * without SA_RESTART, so that a change of size interrupts a wait for input. */
static void oofrt_term_install_handlers(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sigemptyset(&sa.sa_mask);
    for (size_t i = 0; i < OOFRT_TERM_SIGNALS; i++) {
        sigaction(oofrt_term_signals[i], NULL, &oofrt_term_old[i]);
        if (oofrt_term_old[i].sa_handler == SIG_DFL) {
            sa.sa_handler = oofrt_term_on_signal;
            sigaction(oofrt_term_signals[i], &sa, NULL);
        }
    }
    sa.sa_handler = oofrt_term_on_winch;
    sigaction(SIGWINCH, &sa, &oofrt_term_old_winch);
}

static void oofrt_term_remove_handlers(void) {
    for (size_t i = 0; i < OOFRT_TERM_SIGNALS; i++) {
        sigaction(oofrt_term_signals[i], &oofrt_term_old[i], NULL);
    }
    sigaction(SIGWINCH, &oofrt_term_old_winch, NULL);
}

int64_t oofrt_term_enter_raw(const uint8_t *leave, size_t len) {
    if (oofrt_term_raw) {
        return -(int64_t)OOFSAL_EBUSY;
    }
    if (len > OOFRT_TERM_LEAVE_CAP) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    if (!isatty(1)) {
        return -(int64_t)OOFSAL_ENOT_TERMINAL;
    }
    struct termios raw;
    if (tcgetattr(0, &oofrt_term_saved) != 0) {
        return -(int64_t)oofrt_error_code(errno);
    }
    raw = oofrt_term_saved;
    /* the flags of cfmakeraw (not in POSIX): bytes as typed, no echo, no line editing, no signal keys, no output
     * processing; a read returns as soon as one byte is there */
    raw.c_iflag &= ~(tcflag_t)(IGNBRK | BRKINT | PARMRK | ISTRIP | INLCR | IGNCR | ICRNL | IXON);
    raw.c_oflag &= ~(tcflag_t)OPOST;
    raw.c_lflag &= ~(tcflag_t)(ECHO | ECHONL | ICANON | ISIG | IEXTEN);
    raw.c_cflag &= ~(tcflag_t)(CSIZE | PARENB);
    raw.c_cflag |= CS8;
    raw.c_cc[VMIN] = 1;
    raw.c_cc[VTIME] = 0;
    if (len) { /* an empty slice may have no address */
        memcpy(oofrt_term_leave, leave, len);
    }
    oofrt_term_leave_len = len;
    if (!oofrt_term_at_exit) {
        oofrt_term_at_exit = atexit(oofrt_term_restore_at_exit) == 0;
    }
    if (tcsetattr(0, TCSANOW, &raw) != 0) {
        return -(int64_t)oofrt_error_code(errno);
    }
    oofrt_term_resized = 0;
    oofrt_term_raw = 1;
    oofrt_term_install_handlers();
    return 0;
}

int64_t oofrt_term_leave_raw(void) {
    if (!oofrt_term_raw) {
        return 0;
    }
    fflush(stdout);
    oofrt_term_remove_handlers();
    oofrt_term_restore();
    return 0;
}

int64_t oofrt_term_wait_input(int64_t timeout_ns) {
    fflush(stdout);
    struct pollfd fd = {0, POLLIN, 0};
    int ms = timeout_ns < 0 ? -1 : (int)(timeout_ns / 1000000 > INT_MAX ? INT_MAX : (timeout_ns + 999999) / 1000000);
    int n = poll(&fd, 1, ms);
    if (n < 0) {
        return errno == EINTR ? 0 : -(int64_t)oofrt_error_code(errno);
    }
    return n > 0 ? 1 : 0;
}

uint8_t oofrt_term_take_resized(void) {
    uint8_t resized = oofrt_term_resized != 0;
    oofrt_term_resized = 0;
    return resized;
}
