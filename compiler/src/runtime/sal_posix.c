/* Helpers of the SAL port `posix` (liboof/sal/posix/): thin wrappers around the C library and POSIX for Linux,
 * macOS and the other Unix systems. The console helpers and the error codes are part of oofrt.c, whose output
 * (`print`, panics) shares the console's buffer; this file is compiled only into programs that call one of its
 * functions.
 *
 * They exist where the oof side cannot call libc portably by itself: `errno` (a macro: `__errno_location()` on
 * glibc, `__error()` on macOS), the `O_*` and `SEEK_*` constants and the layout of `struct stat`, `struct timespec`
 * and `struct dirent`, which differ between the systems. Every function is one system call plus this translation;
 * nothing is buffered or retried.
 *
 * Conventions: a function that can fail returns a negative portable error code (`-OOFSAL_E…`, see oofrt.h) on
 * failure and a non-negative result on success. Paths arrive as pointer and
 * length (oof slices are not zero-terminated) and are copied into a zero-terminated buffer here. */

#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _DEFAULT_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#endif

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <sys/random.h>
#endif

#include "oofrt.h"

#ifndef PATH_MAX
#define PATH_MAX 4096
#endif

/* `-code` of the current `errno`. */
static int64_t oofsal_fail(void) {
    return -(int64_t)oofrt_error_code(errno);
}

/* Copies the path `p`/`len` into `buf` (`PATH_MAX` bytes) with a terminating zero; false if it does not fit or
 * contains a zero byte. */
static int oofsal_path(char *buf, const char *p, size_t len) {
    if (len >= PATH_MAX || memchr(p, 0, len)) {
        return 0;
    }
    memcpy(buf, p, len);
    buf[len] = 0;
    return 1;
}

#define OOFSAL_PATH(buf, p, len)                                                                                \
    char buf[PATH_MAX];                                                                                         \
    if (!oofsal_path(buf, p, len)) return -(int64_t)OOFSAL_EINVALID

/* ---- files ------------------------------------------------------------------------------------------------- */

/* The open flags of liboof/sal/posix/fs.oof (`OpenFlags`, one bit each). */
enum { OOFSAL_READ = 1, OOFSAL_WRITE = 2, OOFSAL_CREATE = 4, OOFSAL_TRUNCATE = 8, OOFSAL_APPEND = 16, OOFSAL_NEW = 32 };

int64_t oofsal_open(const char *path, size_t len, uint32_t flags) {
    OOFSAL_PATH(buf, path, len);
    int rw = flags & (OOFSAL_READ | OOFSAL_WRITE | OOFSAL_APPEND);
    int oflags = (rw == OOFSAL_READ || rw == 0) ? O_RDONLY : (flags & OOFSAL_READ) ? O_RDWR : O_WRONLY;
    if (flags & OOFSAL_CREATE) oflags |= O_CREAT;
    if (flags & OOFSAL_TRUNCATE) oflags |= O_TRUNC;
    if (flags & OOFSAL_APPEND) oflags |= O_APPEND;
    if (flags & OOFSAL_NEW) oflags |= O_CREAT | O_EXCL;
    int fd = open(buf, oflags | O_CLOEXEC, 0666);
    return fd < 0 ? oofsal_fail() : fd;
}

int64_t oofsal_read(int32_t fd, uint8_t *buf, size_t len) {
    ssize_t n = read(fd, buf, len);
    return n < 0 ? oofsal_fail() : (int64_t)n;
}

int64_t oofsal_write(int32_t fd, const uint8_t *bytes, size_t len) {
    ssize_t n = write(fd, bytes, len);
    return n < 0 ? oofsal_fail() : (int64_t)n;
}

/* `whence`: 0 from the start, 1 from the current position, 2 from the end. */
int64_t oofsal_seek(int32_t fd, int64_t offset, int32_t whence) {
    int w = whence == 0 ? SEEK_SET : whence == 1 ? SEEK_CUR : SEEK_END;
    off_t pos = lseek(fd, (off_t)offset, w);
    return pos < 0 ? oofsal_fail() : (int64_t)pos;
}

int64_t oofsal_sync(int32_t fd) {
    return fsync(fd) < 0 ? oofsal_fail() : 0;
}

/* Closes `fd`; the descriptor is released also on failure (POSIX leaves it unspecified, Linux and macOS release
 * it), so the call is never repeated. */
int64_t oofsal_close(int32_t fd) {
    return close(fd) < 0 ? oofsal_fail() : 0;
}

/* The kinds of `FileKind` in liboof/sal/posix/fs.oof. */
enum { OOFSAL_KIND_OTHER = 0, OOFSAL_KIND_FILE = 1, OOFSAL_KIND_DIR = 2, OOFSAL_KIND_SYMLINK = 3 };

static uint8_t oofsal_kind(mode_t mode) {
    if (S_ISREG(mode)) return OOFSAL_KIND_FILE;
    if (S_ISDIR(mode)) return OOFSAL_KIND_DIR;
    if (S_ISLNK(mode)) return OOFSAL_KIND_SYMLINK;
    return OOFSAL_KIND_OTHER;
}

/* Metadata of `path` (following symbolic links unless `nofollow`): size in bytes, kind, and the modification time
 * in seconds and nanoseconds since 1970. */
int64_t oofsal_stat(const char *path, size_t len, uint8_t nofollow, uint64_t *size, uint8_t *kind, int64_t *mtime_s,
                    uint32_t *mtime_ns) {
    OOFSAL_PATH(buf, path, len);
    struct stat st;
    if ((nofollow ? lstat(buf, &st) : stat(buf, &st)) < 0) {
        return oofsal_fail();
    }
    *size = (uint64_t)st.st_size;
    *kind = oofsal_kind(st.st_mode);
#if defined(__APPLE__)
    *mtime_s = (int64_t)st.st_mtimespec.tv_sec;
    *mtime_ns = (uint32_t)st.st_mtimespec.tv_nsec;
#else
    *mtime_s = (int64_t)st.st_mtim.tv_sec;
    *mtime_ns = (uint32_t)st.st_mtim.tv_nsec;
#endif
    return 0;
}

/* Removes a file. `unlink` of a directory fails with EISDIR on Linux but EPERM on macOS: both become IS_DIR. */
int64_t oofsal_remove_file(const char *path, size_t len) {
    OOFSAL_PATH(buf, path, len);
    if (unlink(buf) == 0) {
        return 0;
    }
    int e = errno;
    struct stat st;
    if ((e == EPERM || e == EISDIR) && lstat(buf, &st) == 0 && S_ISDIR(st.st_mode)) {
        return -(int64_t)OOFSAL_EIS_DIR;
    }
    return -(int64_t)oofrt_error_code(e);
}

/* Removes an empty directory. POSIX allows EEXIST besides ENOTEMPTY for a directory with entries: both become
 * NOT_EMPTY. */
int64_t oofsal_remove_dir(const char *path, size_t len) {
    OOFSAL_PATH(buf, path, len);
    if (rmdir(buf) == 0) {
        return 0;
    }
    return errno == EEXIST ? -(int64_t)OOFSAL_ENOT_EMPTY : oofsal_fail();
}

int64_t oofsal_rename(const char *from, size_t from_len, const char *to, size_t to_len) {
    OOFSAL_PATH(a, from, from_len);
    OOFSAL_PATH(b, to, to_len);
    return rename(a, b) < 0 ? oofsal_fail() : 0;
}

int64_t oofsal_create_dir(const char *path, size_t len) {
    OOFSAL_PATH(buf, path, len);
    return mkdir(buf, 0777) < 0 ? oofsal_fail() : 0;
}

/* ---- directories ------------------------------------------------------------------------------------------- */

/* Opens the directory `path`; stores the handle in `*dir`. */
int64_t oofsal_open_dir(const char *path, size_t len, void **dir) {
    OOFSAL_PATH(buf, path, len);
    DIR *d = opendir(buf);
    if (!d) {
        return oofsal_fail();
    }
    *dir = d;
    return 0;
}

/* The next entry of `dir` other than `.` and `..`: copies its name into `name` (`cap` bytes) and returns its
 * length, 0 at the end, `-OOFSAL_EINVALID` if the name does not fit; stores its kind in `*kind`. */
int64_t oofsal_read_dir(void *dir, uint8_t *name, size_t cap, uint8_t *kind) {
    for (;;) {
        errno = 0;
        struct dirent *e = readdir((DIR *)dir);
        if (!e) {
            return errno ? oofsal_fail() : 0;
        }
        size_t n = strlen(e->d_name);
        if ((n == 1 && e->d_name[0] == '.') || (n == 2 && e->d_name[0] == '.' && e->d_name[1] == '.')) {
            continue;
        }
        if (n > cap) {
            return -(int64_t)OOFSAL_EINVALID;
        }
        memcpy(name, e->d_name, n);
        switch (e->d_type) {
        case DT_REG: *kind = OOFSAL_KIND_FILE; break;
        case DT_DIR: *kind = OOFSAL_KIND_DIR; break;
        case DT_LNK: *kind = OOFSAL_KIND_SYMLINK; break;
        default: *kind = OOFSAL_KIND_OTHER; break;
        }
        return (int64_t)n;
    }
}

int64_t oofsal_close_dir(void *dir) {
    return closedir((DIR *)dir) < 0 ? oofsal_fail() : 0;
}

/* ---- environment ------------------------------------------------------------------------------------------- */

/* The command-line arguments, stored by the C `main` of programs that use `sal.env` (and only by them). */
static int oofsal_argc;
static char **oofsal_argv;

void oofsal_set_args(int argc, char **argv) {
    oofsal_argc = argc;
    oofsal_argv = argv;
}

size_t oofsal_arg_count(void) {
    return oofsal_argc > 0 ? (size_t)oofsal_argc : 0;
}

/* The argument `i` (< `oofsal_arg_count()`), zero-terminated; its length in `*len`. */
const char *oofsal_arg(size_t i, size_t *len) {
    const char *a = oofsal_argv[i];
    *len = strlen(a);
    return a;
}

/* The value of the environment variable `name`, or NULL; its length in `*len`. */
const char *oofsal_var(const char *name, size_t name_len, size_t *len) {
    char buf[256];
    if (name_len >= sizeof buf || memchr(name, 0, name_len) || memchr(name, '=', name_len)) {
        return NULL;
    }
    memcpy(buf, name, name_len);
    buf[name_len] = 0;
    const char *v = getenv(buf);
    if (v) {
        *len = strlen(v);
    }
    return v;
}

/* Copies the current directory into `buf` (`cap` bytes); returns its length. */
int64_t oofsal_current_dir(uint8_t *buf, size_t cap) {
    char tmp[PATH_MAX];
    if (!getcwd(tmp, sizeof tmp)) {
        return oofsal_fail();
    }
    size_t n = strlen(tmp);
    if (n > cap) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    memcpy(buf, tmp, n);
    return (int64_t)n;
}

/* ---- time -------------------------------------------------------------------------------------------------- */

/* Nanoseconds of the monotonic clock (`monotonic`) or of the wall clock since 1970. */
int64_t oofsal_clock(uint8_t monotonic) {
    struct timespec ts;
    clock_gettime(monotonic ? CLOCK_MONOTONIC : CLOCK_REALTIME, &ts);
    return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

/* Sleeps `ns` nanoseconds; returns early with `-OOFSAL_EINTERRUPTED` when a signal arrives. */
int64_t oofsal_sleep(uint64_t ns) {
    struct timespec ts = {(time_t)(ns / 1000000000), (long)(ns % 1000000000)};
    return nanosleep(&ts, NULL) < 0 ? oofsal_fail() : 0;
}

/* ---- randomness -------------------------------------------------------------------------------------------- */

/* Fills `buf` with random bytes of the operating system (`getentropy`, at most 256 bytes per call). */
int64_t oofsal_random(uint8_t *buf, size_t len) {
    while (len > 0) {
        size_t n = len < 256 ? len : 256;
        if (getentropy(buf, n) < 0) {
            return oofsal_fail();
        }
        buf += n;
        len -= n;
    }
    return 0;
}
