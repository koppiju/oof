/* The console of Windows: reading standard input and controlling the terminal (`std.term`). Included by oofrt.c, whose output
 * shares the buffer of standard output. The counterpart for Linux and macOS is oofrt_console_posix.c.
 *
 * Input from a console is read as UTF-16 and handed out as UTF-8: the byte functions of the system replace characters
 * outside of ASCII. */

/* `-code` of the last error of the system */
static int64_t oofrt_console_fail(void) {
    switch (GetLastError()) {
    case ERROR_INVALID_HANDLE: return -(int64_t)OOFSAL_ENOT_TERMINAL;
    case ERROR_ACCESS_DENIED: return -(int64_t)OOFSAL_EDENIED;
    case ERROR_OPERATION_ABORTED: return -(int64_t)OOFSAL_EINTERRUPTED;
    default: return -(int64_t)OOFSAL_EOTHER;
    }
}

/* whether the standard handle `which` is a console */
static bool oofrt_is_console(DWORD which) {
    DWORD mode;
    return GetConsoleMode(GetStdHandle(which), &mode) != 0;
}

/* the bytes of characters read but not handed out yet, and a first half of a surrogate pair; several threads may read */
static SRWLOCK oofrt_input_lock = SRWLOCK_INIT; /* guards the three variables below */
static uint8_t oofrt_input_bytes[4 * 256];
static size_t oofrt_input_at, oofrt_input_len;
static wchar_t oofrt_input_high;

/* whether raw mode is on (then no key ends the input) */
static volatile LONG oofrt_term_raw;

/* Reads characters of the console into `oofrt_input_bytes`, under the lock; 0 at the end of the input (Ctrl+Z at the start of a line), or a
 * negative error code. */
static int64_t oofrt_console_fill(void) {
    wchar_t text[256];
    DWORD kept = 0, n = 0;
    if (oofrt_input_high) {
        text[kept++] = oofrt_input_high;
        oofrt_input_high = 0;
    }
    if (!ReadConsoleW(GetStdHandle(STD_INPUT_HANDLE), text + kept, 256 - kept, &n, NULL)) {
        return oofrt_console_fail();
    }
    if (n == 0 || (!oofrt_term_raw && text[kept] == 0x1a)) {
        return 0;
    }
    n += kept;
    if (IS_HIGH_SURROGATE(text[n - 1])) {
        oofrt_input_high = text[--n];
    }
    oofrt_input_at = 0;
    int bytes = n ? WideCharToMultiByte(CP_UTF8, 0, text, (int)n, (char *)oofrt_input_bytes, sizeof oofrt_input_bytes, NULL, NULL) : 0;
    oofrt_input_len = (size_t)bytes;
    return 1;
}

/* Whether a read of 0 bytes from `h` is the end. A pipe also gives 0 bytes if the other end has written none; then it is
 * still open. */
bool oofrt_read_ended(void *h) { return GetFileType(h) != FILE_TYPE_PIPE || !PeekNamedPipe(h, NULL, 0, NULL, NULL, NULL); }

/* Reads from standard input that is a file or a pipe. */
static int64_t oofrt_redirected_read(uint8_t *buf, size_t len) {
    HANDLE in = GetStdHandle(STD_INPUT_HANDLE);
    DWORD n;
    for (;;) {
        if (!ReadFile(in, buf, len > INT_MAX ? INT_MAX : (DWORD)len, &n, NULL)) {
            DWORD e = GetLastError();
            return e == ERROR_BROKEN_PIPE || e == ERROR_HANDLE_EOF ? 0 : -(int64_t)oofrt_error_code(e == ERROR_INVALID_HANDLE ? EBADF : EIO);
        }
        if (n || oofrt_read_ended(in)) {
            return n;
        }
    }
}

/* Whether bytes of the console are waiting to be handed out. While another thread reads, none are: they are for it. */
static bool oofrt_input_waits(void) {
    if (!TryAcquireSRWLockExclusive(&oofrt_input_lock)) {
        return false;
    }
    bool waits = oofrt_input_at < oofrt_input_len;
    ReleaseSRWLockExclusive(&oofrt_input_lock);
    return waits;
}

/* Reads from standard input, after flushing standard output (so that a prompt is visible). */
int64_t oofrt_console_read(uint8_t *buf, size_t len) {
    fflush(stdout);
    if (len == 0) {
        return 0;
    }
    if (!oofrt_is_console(STD_INPUT_HANDLE)) {
        return oofrt_redirected_read(buf, len);
    }
    AcquireSRWLockExclusive(&oofrt_input_lock);
    int64_t result = 1;
    while (result > 0 && oofrt_input_at == oofrt_input_len) {
        result = oofrt_console_fill();
    }
    if (result > 0) {
        size_t n = oofrt_input_len - oofrt_input_at;
        n = n < len ? n : len;
        memcpy(buf, oofrt_input_bytes + oofrt_input_at, n);
        oofrt_input_at += n;
        result = (int64_t)n;
    }
    ReleaseSRWLockExclusive(&oofrt_input_lock);
    return result;
}

/* ---- terminal control -------------------------------------------------------------------------------------- */

/* The state of raw mode: the modes to restore and the bytes to write before (`leave`). Only one thread may switch raw mode;
 * the handler of control events reads the state, which is written completely before `oofrt_term_raw` is set. */
static DWORD oofrt_term_saved_in, oofrt_term_saved_out;
static uint8_t oofrt_term_leave[OOFRT_TERM_LEAVE_CAP];
static size_t oofrt_term_leave_len;
static bool oofrt_term_at_exit;
/* the size last seen in raw mode: the system reports no change of the size in a way that `ReadConsoleW` leaves visible */
static uint16_t oofrt_term_cols, oofrt_term_rows;

uint8_t oofrt_term_is_terminal(void) { return oofrt_is_console(STD_INPUT_HANDLE) && oofrt_is_console(STD_OUTPUT_HANDLE); }

int64_t oofrt_term_size(uint16_t *cols, uint16_t *rows) {
    CONSOLE_SCREEN_BUFFER_INFO info;
    if (!GetConsoleScreenBufferInfo(GetStdHandle(STD_OUTPUT_HANDLE), &info)) {
        return oofrt_console_fail();
    }
    *cols = (uint16_t)(info.srWindow.Right - info.srWindow.Left + 1);
    *rows = (uint16_t)(info.srWindow.Bottom - info.srWindow.Top + 1);
    return 0;
}

/* Writes the leave bytes and restores the saved modes, if raw mode is on. */
static void oofrt_term_restore(void) {
    if (!InterlockedExchange(&oofrt_term_raw, 0)) {
        return;
    }
    HANDLE out = GetStdHandle(STD_OUTPUT_HANDLE);
    DWORD written;
    WriteFile(out, oofrt_term_leave, (DWORD)oofrt_term_leave_len, &written, NULL);
    SetConsoleMode(out, oofrt_term_saved_out);
    SetConsoleMode(GetStdHandle(STD_INPUT_HANDLE), oofrt_term_saved_in);
}

/* At exit: the frame still buffered in standard output comes before the leave bytes. */
static void oofrt_term_restore_at_exit(void) {
    if (oofrt_term_raw) {
        fflush(stdout);
        oofrt_term_restore();
    }
}

/* The console is closed or the program is ended from outside: restore the terminal, then let the system end the program. */
static BOOL WINAPI oofrt_term_on_control(DWORD event) {
    (void)event;
    oofrt_term_restore();
    return FALSE;
}

int64_t oofrt_term_enter_raw(const uint8_t *leave, size_t len) {
    if (oofrt_term_raw) {
        return -(int64_t)OOFSAL_EBUSY;
    }
    if (len > OOFRT_TERM_LEAVE_CAP) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    HANDLE in = GetStdHandle(STD_INPUT_HANDLE), out = GetStdHandle(STD_OUTPUT_HANDLE);
    if (!GetConsoleMode(in, &oofrt_term_saved_in) || !GetConsoleMode(out, &oofrt_term_saved_out)) {
        return -(int64_t)OOFSAL_ENOT_TERMINAL;
    }
    if (len) { /* an empty slice may have no address */
        memcpy(oofrt_term_leave, leave, len);
    }
    oofrt_term_leave_len = len;
    if (!oofrt_term_at_exit) {
        oofrt_term_at_exit = atexit(oofrt_term_restore_at_exit) == 0;
    }
    /* keys as typed, special keys as the sequences other terminals send, no echo, no line editing, no signal keys; the
     * output understands sequences and leaves line ends alone */
    if (!SetConsoleMode(in, ENABLE_VIRTUAL_TERMINAL_INPUT)) {
        return oofrt_console_fail();
    }
    if (!SetConsoleMode(out, ENABLE_PROCESSED_OUTPUT | ENABLE_VIRTUAL_TERMINAL_PROCESSING | DISABLE_NEWLINE_AUTO_RETURN)) {
        int64_t failed = oofrt_console_fail();
        SetConsoleMode(in, oofrt_term_saved_in);
        return failed;
    }
    oofrt_term_size(&oofrt_term_cols, &oofrt_term_rows);
    InterlockedExchange(&oofrt_term_raw, 1);
    SetConsoleCtrlHandler(oofrt_term_on_control, TRUE);
    return 0;
}

int64_t oofrt_term_leave_raw(void) {
    if (!oofrt_term_raw) {
        return 0;
    }
    fflush(stdout);
    SetConsoleCtrlHandler(oofrt_term_on_control, FALSE);
    oofrt_term_restore();
    return 0;
}

/* Removes the events at the front of the console's input that give no character (keys released, focus, size); whether a
 * character is there. */
static bool oofrt_console_has_character(HANDLE in) {
    INPUT_RECORD event;
    DWORD n;
    while (PeekConsoleInputW(in, &event, 1, &n) && n) {
        if (event.EventType == KEY_EVENT && event.Event.KeyEvent.bKeyDown && event.Event.KeyEvent.uChar.UnicodeChar) {
            return true;
        }
        ReadConsoleInputW(in, &event, 1, &n);
    }
    return false;
}

/* whether the size of the terminal has changed since it was last asked for */
static bool oofrt_term_size_changed(void) {
    uint16_t cols, rows;
    return oofrt_term_raw && oofrt_term_size(&cols, &rows) == 0 && (cols != oofrt_term_cols || rows != oofrt_term_rows);
}

/* the longest wait before the size of the terminal, or a pipe, is looked at again */
#define OOFRT_INPUT_POLL_MS 50

/* Waits for input, at most `timeout_ns` (negative: no limit): 1 if there is some (or its end), 0 if the time is over or the
 * size of the terminal has changed. */
int64_t oofrt_term_wait_input(int64_t timeout_ns) {
    fflush(stdout);
    HANDLE in = GetStdHandle(STD_INPUT_HANDLE);
    bool console = oofrt_is_console(STD_INPUT_HANDLE), pipe = GetFileType(in) == FILE_TYPE_PIPE;
    if (!console && !pipe) {
        return 1; /* a file never blocks */
    }
    ULONGLONG limit = timeout_ns < 0 ? 0 : (ULONGLONG)(timeout_ns / 1000000 + (timeout_ns % 1000000 != 0));
    ULONGLONG start = GetTickCount64();
    for (;;) {
        if (oofrt_input_waits()) {
            return 1;
        }
        DWORD ready = 0;
        if (console ? oofrt_console_has_character(in) : (!PeekNamedPipe(in, NULL, 0, NULL, &ready, NULL) || ready)) {
            return 1;
        }
        ULONGLONG passed = GetTickCount64() - start;
        if ((timeout_ns >= 0 && passed >= limit) || oofrt_term_size_changed()) {
            return 0;
        }
        DWORD step = timeout_ns >= 0 && limit - passed < OOFRT_INPUT_POLL_MS ? (DWORD)(limit - passed) : OOFRT_INPUT_POLL_MS;
        if (console) {
            WaitForSingleObject(in, step);
        } else {
            Sleep(step);
        }
    }
}

uint8_t oofrt_term_take_resized(void) {
    if (!oofrt_term_size_changed()) {
        return 0;
    }
    oofrt_term_size(&oofrt_term_cols, &oofrt_term_rows);
    return 1;
}
