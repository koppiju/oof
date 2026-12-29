/* Helpers of the SAL port `posix` (liboof/sal/ports/posix/): thin wrappers around the C library and POSIX for Linux,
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

/* Nothing checks what the library promises about these functions: one that keeps a pointer it is given must be declared
 * without `@noescape` in liboof; tests/liboof.rs lists those and says what else the compiler assumes about them. */

#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _DEFAULT_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#endif

#include <dirent.h>
#include <spawn.h>
#include <errno.h>
#include <fcntl.h>
#include <grp.h>
#include <limits.h>
#include <poll.h>
#include <pwd.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <sys/random.h>
#endif
#if defined(__linux__)
#include <sys/syscall.h>
#endif

#include "oofrt.h"

extern char **environ;

#ifndef PATH_MAX
#define PATH_MAX 4096
#endif
#ifndef NAME_MAX
#define NAME_MAX 255
#endif

/* `-code` of the current `errno`. */
static int64_t oofsal_fail(void) {
    return -(int64_t)oofrt_error_code(errno);
}

/* Copies the path `p`/`len` into `buf` (`PATH_MAX` bytes) with a terminating zero; false if it does not fit or
 * contains a zero byte. */
static int oofsal_path(char *buf, const char *p, size_t len) {
    if (len >= PATH_MAX || (len && memchr(p, 0, len))) { /* an empty slice may have no address */
        return 0;
    }
    if (len) {
        memcpy(buf, p, len);
    }
    buf[len] = 0;
    return 1;
}

#define OOFSAL_PATH(buf, p, len)                                                                                \
    char buf[PATH_MAX];                                                                                         \
    if (!oofsal_path(buf, p, len)) return -(int64_t)OOFSAL_EINVALID

/* ---- files ------------------------------------------------------------------------------------------------- */

/* The open flags of liboof/sal/ports/posix/fs.oof (`OpenFlags`, one bit each). */
enum { OOFSAL_READ = 1, OOFSAL_WRITE = 2, OOFSAL_CREATE = 4, OOFSAL_TRUNCATE = 8, OOFSAL_APPEND = 16, OOFSAL_NEW = 32 };

/* Opens `path` as `flags` say; a created file gets the permission bits `mode` minus the process's umask. */
int64_t oofsal_open(const char *path, size_t len, uint32_t flags, uint32_t mode) {
    OOFSAL_PATH(buf, path, len);
    int rw = flags & (OOFSAL_READ | OOFSAL_WRITE | OOFSAL_APPEND);
    int oflags = (rw == OOFSAL_READ || rw == 0) ? O_RDONLY : (flags & OOFSAL_READ) ? O_RDWR : O_WRONLY;
    if (flags & OOFSAL_CREATE) oflags |= O_CREAT;
    if (flags & OOFSAL_TRUNCATE) oflags |= O_TRUNC;
    if (flags & OOFSAL_APPEND) oflags |= O_APPEND;
    if (flags & OOFSAL_NEW) oflags |= O_CREAT | O_EXCL;
    int fd = open(buf, oflags | O_CLOEXEC, (mode_t)(mode & 07777));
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

/* Reads `len` bytes at most at the offset `offset` into `buf`; the file position does not change. */
int64_t oofsal_read_at(int32_t fd, uint8_t *buf, size_t len, uint64_t offset) {
    if (offset > (uint64_t)INT64_MAX) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    ssize_t n = pread(fd, buf, len, (off_t)offset);
    return n < 0 ? oofsal_fail() : (int64_t)n;
}

/* Writes `len` bytes at most at the offset `offset`; the file position does not change. */
int64_t oofsal_write_at(int32_t fd, const uint8_t *bytes, size_t len, uint64_t offset) {
    if (offset > (uint64_t)INT64_MAX) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    ssize_t n = pwrite(fd, bytes, len, (off_t)offset);
    return n < 0 ? oofsal_fail() : (int64_t)n;
}

/* Writes the data of `fd` (and with `all` its metadata) through to the storage device. On macOS `fsync` only hands
 * the data to the drive, which may keep it in its cache: `F_FULLFSYNC` flushes that cache too. File systems that do
 * not support it fail with ENOTSUP, EINVAL or ENOTTY, where `fsync` is the best there is. macOS has no
 * `fdatasync` declaration, so both kinds use `F_FULLFSYNC` there. */
int64_t oofsal_sync(int32_t fd, uint8_t all) {
#if defined(__APPLE__)
    (void)all;
    if (fcntl(fd, F_FULLFSYNC) == 0) {
        return 0;
    }
    if (errno != ENOTSUP && errno != EINVAL && errno != ENOTTY) {
        return oofsal_fail();
    }
    return fsync(fd) < 0 ? oofsal_fail() : 0;
#else
    return (all ? fsync(fd) : fdatasync(fd)) < 0 ? oofsal_fail() : 0;
#endif
}

/* Truncates or extends the file `fd` to `len` bytes; new bytes read as zero. */
int64_t oofsal_set_len(int32_t fd, uint64_t len) {
    if (len > (uint64_t)INT64_MAX) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    return ftruncate(fd, (off_t)len) < 0 ? oofsal_fail() : 0;
}

/* Sets the permission bits of the open file `fd` to `mode` (`07777` at most). */
int64_t oofsal_set_fd_permissions(int32_t fd, uint32_t mode) {
    return fchmod(fd, (mode_t)(mode & 07777)) < 0 ? oofsal_fail() : 0;
}

/* A new descriptor for the open file `fd`, with close-on-exec set: both share the position and the open flags. */
int64_t oofsal_duplicate(int32_t fd) {
    int dup = fcntl(fd, F_DUPFD_CLOEXEC, 0);
    return dup < 0 ? oofsal_fail() : dup;
}

/* Copies at most `len` bytes from the position of `from` to the position of `to` inside the kernel, moving both
 * positions (Linux: `copy_file_range`, by `syscall`, which needs neither `_GNU_SOURCE` nor a C library that declares
 * it); returns the number of bytes copied, 0 at the end of `from`. `-OOFSAL_EUNSUPPORTED` where the system cannot copy
 * between the two files this way, for the caller to copy through a buffer instead: other systems, a kernel without
 * the call (ENOSYS), files on different file systems before Linux 5.19 (EXDEV), special files (EINVAL), file systems
 * without support (EOPNOTSUPP), a destination in append mode (EBADF) and seccomp filters that refuse the call (EPERM).
 * Copying through the buffer reports the real error where there is one. */
int64_t oofsal_copy_range(int32_t from, int32_t to, size_t len) {
#if defined(__linux__) && defined(SYS_copy_file_range)
    long n = syscall(SYS_copy_file_range, from, (void *)0, to, (void *)0, len, 0u);
    if (n >= 0) {
        return (int64_t)n;
    }
    switch (errno) {
    case ENOSYS:
    case EXDEV:
    case EINVAL:
    case EOPNOTSUPP:
    case EBADF:
    case EPERM: return -(int64_t)OOFSAL_EUNSUPPORTED;
    default: return oofsal_fail();
    }
#else
    (void)from;
    (void)to;
    (void)len;
    return -(int64_t)OOFSAL_EUNSUPPORTED;
#endif
}

/* Closes `fd`; the descriptor is released also on failure (POSIX leaves it unspecified, Linux and macOS release
 * it), so the call is never repeated. */
int64_t oofsal_close(int32_t fd) {
    return close(fd) < 0 ? oofsal_fail() : 0;
}

/* The kinds of `FileKind` in liboof/sal/ports/posix/fs.oof, and the kind of a directory entry that the file system does not
 * report (`DT_UNKNOWN`). */
enum { OOFSAL_KIND_OTHER = 0, OOFSAL_KIND_FILE = 1, OOFSAL_KIND_DIR = 2, OOFSAL_KIND_SYMLINK = 3, OOFSAL_KIND_UNKNOWN = 4 };

static uint8_t oofsal_kind(mode_t mode) {
    if (S_ISREG(mode)) return OOFSAL_KIND_FILE;
    if (S_ISDIR(mode)) return OOFSAL_KIND_DIR;
    if (S_ISLNK(mode)) return OOFSAL_KIND_SYMLINK;
    return OOFSAL_KIND_OTHER;
}

/* Stores the metadata of `st`: size in bytes, kind, permission bits, the modification time in seconds and
 * nanoseconds since 1970, and the numbers of the owner and the group. */
static void oofsal_metadata(const struct stat *st, uint64_t *size, uint8_t *kind, uint32_t *permissions,
                            int64_t *mtime_s, uint32_t *mtime_ns, uint32_t *uid, uint32_t *gid) {
    *size = (uint64_t)st->st_size;
    *kind = oofsal_kind(st->st_mode);
    *permissions = (uint32_t)(st->st_mode & 07777);
    *uid = (uint32_t)st->st_uid;
    *gid = (uint32_t)st->st_gid;
#if defined(__APPLE__)
    *mtime_s = (int64_t)st->st_mtimespec.tv_sec;
    *mtime_ns = (uint32_t)st->st_mtimespec.tv_nsec;
#else
    *mtime_s = (int64_t)st->st_mtim.tv_sec;
    *mtime_ns = (uint32_t)st->st_mtim.tv_nsec;
#endif
}

/* Metadata of `path` (following symbolic links unless `nofollow`), see `oofsal_metadata`. */
int64_t oofsal_stat(const char *path, size_t len, uint8_t nofollow, uint64_t *size, uint8_t *kind,
                    uint32_t *permissions, int64_t *mtime_s, uint32_t *mtime_ns, uint32_t *uid, uint32_t *gid) {
    OOFSAL_PATH(buf, path, len);
    struct stat st;
    if ((nofollow ? lstat(buf, &st) : stat(buf, &st)) < 0) {
        return oofsal_fail();
    }
    oofsal_metadata(&st, size, kind, permissions, mtime_s, mtime_ns, uid, gid);
    return 0;
}

/* Metadata of the open file `fd`, see `oofsal_metadata`. */
int64_t oofsal_fstat(int32_t fd, uint64_t *size, uint8_t *kind, uint32_t *permissions, int64_t *mtime_s,
                     uint32_t *mtime_ns, uint32_t *uid, uint32_t *gid) {
    struct stat st;
    if (fstat(fd, &st) < 0) {
        return oofsal_fail();
    }
    oofsal_metadata(&st, size, kind, permissions, mtime_s, mtime_ns, uid, gid);
    return 0;
}

/* Moves `name`, which lies in the buffer `out` (`cap` bytes) or in memory of the C library, to the start of `out`;
 * returns its length. `error` is the result of the lookup, `ERANGE` for a buffer that is too small. All but the name is
 * cleared: the lookup leaves the rest of the entry in `out`, for a group an array of pointers into `out` itself, and
 * its callers are declared `@noescape`. */
static int64_t oofsal_account_name(int error, const char *name, uint8_t *out, size_t cap) {
    int64_t length;
    if (error) {
        length = -(int64_t)(error == ERANGE ? OOFSAL_EINVALID : oofrt_error_code(error));
    } else if (!name) {
        length = -(int64_t)OOFSAL_ENOT_FOUND;
    } else if (strlen(name) > cap) {
        length = -(int64_t)OOFSAL_EINVALID;
    } else {
        length = (int64_t)strlen(name);
        memmove(out, name, (size_t)length);
    }
    size_t kept = length > 0 ? (size_t)length : 0;
    memset(out + kept, 0, cap - kept);
    return length;
}

/* Copies the name of the user `uid` into `out` (`cap` bytes, which the lookup uses for the whole entry); returns its
 * length. */
int64_t oofsal_user_name(uint32_t uid, uint8_t *out, size_t cap) {
    struct passwd entry, *found = NULL;
    int error = getpwuid_r((uid_t)uid, &entry, (char *)out, cap, &found);
    return oofsal_account_name(error, found ? found->pw_name : NULL, out, cap);
}

/* Copies the name of the group `gid` into `out`, like `oofsal_user_name`. */
int64_t oofsal_group_name(uint32_t gid, uint8_t *out, size_t cap) {
    struct group entry, *found = NULL;
    int error = getgrgid_r((gid_t)gid, &entry, (char *)out, cap, &found);
    return oofsal_account_name(error, found ? found->gr_name : NULL, out, cap);
}

/* Sets the permission bits of `path` (following symbolic links) to `mode` (`07777` at most). */
int64_t oofsal_set_permissions(const char *path, size_t len, uint32_t mode) {
    OOFSAL_PATH(buf, path, len);
    return chmod(buf, (mode_t)(mode & 07777)) < 0 ? oofsal_fail() : 0;
}

/* Creates the symbolic link `link` pointing to `target` (stored as given, not resolved). */
int64_t oofsal_symlink(const char *target, size_t target_len, const char *link, size_t link_len) {
    OOFSAL_PATH(a, target, target_len);
    OOFSAL_PATH(b, link, link_len);
    return symlink(a, b) < 0 ? oofsal_fail() : 0;
}

/* Creates the hard link `link` to the file `target`. A symbolic link `target` is linked itself, not followed:
 * `linkat` without `AT_SYMLINK_FOLLOW`, where `link` follows it on macOS but not on Linux. */
int64_t oofsal_hard_link(const char *target, size_t target_len, const char *link, size_t link_len) {
    OOFSAL_PATH(a, target, target_len);
    OOFSAL_PATH(b, link, link_len);
    return linkat(AT_FDCWD, a, AT_FDCWD, b, 0) < 0 ? oofsal_fail() : 0;
}

/* Copies the target of the symbolic link `path` into `out` (`cap` bytes); returns its length. A target that fills
 * `out` completely may have been cut off: `-OOFSAL_EINVALID` then. */
int64_t oofsal_read_link(const char *path, size_t len, uint8_t *out, size_t cap) {
    OOFSAL_PATH(buf, path, len);
    ssize_t n = readlink(buf, (char *)out, cap);
    if (n < 0) {
        return oofsal_fail();
    }
    return (size_t)n >= cap ? -(int64_t)OOFSAL_EINVALID : (int64_t)n;
}

/* Copies the absolute path of `path` without symbolic links, `.` and `..` (`realpath`) into `out` (`cap` bytes);
 * returns its length. */
int64_t oofsal_real_path(const char *path, size_t len, uint8_t *out, size_t cap) {
    OOFSAL_PATH(buf, path, len);
    char resolved[PATH_MAX];
    if (!realpath(buf, resolved)) {
        return oofsal_fail();
    }
    size_t n = strlen(resolved);
    if (n > cap) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    memcpy(out, resolved, n);
    return (int64_t)n;
}

/* `-code` of a failed `unlinkat(dir, name, 0)`. Removing a directory as a file fails with EISDIR on Linux but EPERM
 * on macOS: both become IS_DIR. */
static int64_t oofsal_unlink_failed(int dir, const char *name) {
    int e = errno;
    struct stat st;
    if ((e == EPERM || e == EISDIR) && fstatat(dir, name, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISDIR(st.st_mode)) {
        return -(int64_t)OOFSAL_EIS_DIR;
    }
    return -(int64_t)oofrt_error_code(e);
}

/* `-code` of a failed `unlinkat(dir, name, AT_REMOVEDIR)`. POSIX allows EEXIST besides ENOTEMPTY for a directory with
 * entries: both become NOT_EMPTY. */
static int64_t oofsal_rmdir_failed(void) {
    return errno == EEXIST ? -(int64_t)OOFSAL_ENOT_EMPTY : oofsal_fail();
}

/* Removes a file (or a symbolic link itself); IS_DIR for a directory. */
int64_t oofsal_remove_file(const char *path, size_t len) {
    OOFSAL_PATH(buf, path, len);
    return unlink(buf) == 0 ? 0 : oofsal_unlink_failed(AT_FDCWD, buf);
}

/* Removes an empty directory. */
int64_t oofsal_remove_dir(const char *path, size_t len) {
    OOFSAL_PATH(buf, path, len);
    return rmdir(buf) == 0 ? 0 : oofsal_rmdir_failed();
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

/* Waits until `a` or `b` can be read without blocking (data, the end of the file, or an error to report): bit 0 for
 * `a`, bit 1 for `b`. */
int64_t oofsal_wait_readable(int32_t a, int32_t b) {
    struct pollfd fds[2] = {{a, POLLIN, 0}, {b, POLLIN, 0}};
    if (poll(fds, 2, -1) < 0) {
        return oofsal_fail();
    }
    int64_t ready = 0;
    for (int i = 0; i < 2; i++) {
        if (fds[i].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)) {
            ready |= 1 << i;
        }
    }
    return ready;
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
 * length, 0 at the end, `-OOFSAL_EINVALID` if the name does not fit; stores its kind in `*kind`, `OOFSAL_KIND_UNKNOWN`
 * where the file system does not report it in the listing. */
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
        case DT_UNKNOWN: *kind = OOFSAL_KIND_UNKNOWN; break;
        default: *kind = OOFSAL_KIND_OTHER; break;
        }
        return (int64_t)n;
    }
}

int64_t oofsal_close_dir(void *dir) {
    return closedir((DIR *)dir) < 0 ? oofsal_fail() : 0;
}

/* ---- directory handles: entries opened and removed relative to an open directory -------------------------------- */

/* Copies the entry name `p`/`len` into `buf` (`NAME_MAX + 1` bytes) with a terminating zero; false unless it is one
 * path component: not empty, not `.` or `..`, without `/` or a zero byte. Such a name never leaves the directory. */
static int oofsal_entry_name(char *buf, const char *p, size_t len) {
    if (len == 0 || len > NAME_MAX || memchr(p, '/', len) || memchr(p, 0, len)) {
        return 0;
    }
    if ((len == 1 && p[0] == '.') || (len == 2 && p[0] == '.' && p[1] == '.')) {
        return 0;
    }
    memcpy(buf, p, len);
    buf[len] = 0;
    return 1;
}

#define OOFSAL_ENTRY_NAME(buf, p, len)                                                                          \
    char buf[NAME_MAX + 1];                                                                                     \
    if (!oofsal_entry_name(buf, p, len)) return -(int64_t)OOFSAL_EINVALID

/* Opens the directory `name` relative to `dir` (`AT_FDCWD`: a path relative to the current directory) without
 * following a symbolic link at its last component; returns the descriptor. A symbolic link fails like any other
 * non-directory, with NOT_DIR: `O_NOFOLLOW` reports it as ELOOP (Linux, macOS), EMLINK (FreeBSD) or EFTYPE
 * (NetBSD). */
static int64_t oofsal_open_dir_nofollow(int dir, const char *name) {
    int fd = openat(dir, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (fd >= 0) {
        return fd;
    }
    int e = errno;
#if defined(EFTYPE)
    if (e == EFTYPE) e = ENOTDIR;
#endif
    if (e == ELOOP || e == EMLINK) e = ENOTDIR;
    return -(int64_t)oofrt_error_code(e);
}

/* Opens the directory `path` as a handle, not through a symbolic link at its last component. */
int64_t oofsal_open_dir_handle(const char *path, size_t len) {
    OOFSAL_PATH(buf, path, len);
    return oofsal_open_dir_nofollow(AT_FDCWD, buf);
}

/* Opens the subdirectory `name` of the directory `dir` as a handle, not through a symbolic link. */
int64_t oofsal_open_dir_at(int32_t dir, const char *name, size_t len) {
    OOFSAL_ENTRY_NAME(buf, name, len);
    return oofsal_open_dir_nofollow(dir, buf);
}

/* Opens a stream over the entries of the directory `dir`, from the first one, on a duplicate of the descriptor: the
 * handle stays open and usable after the stream is closed. Stores the stream in `*stream`. */
int64_t oofsal_list_dir_at(int32_t dir, void **stream) {
    int fd = fcntl(dir, F_DUPFD_CLOEXEC, 0);
    if (fd < 0) {
        return oofsal_fail();
    }
    DIR *d = fdopendir(fd);
    if (!d) {
        int64_t r = oofsal_fail();
        close(fd);
        return r;
    }
    /* the duplicate shares the position of `dir`, which an earlier listing may have moved */
    rewinddir(d);
    *stream = d;
    return 0;
}

/* Removes the entry `name` of the directory `dir` that is not a directory; a symbolic link itself, never its target.
 * IS_DIR for a directory. */
int64_t oofsal_remove_file_at(int32_t dir, const char *name, size_t len) {
    OOFSAL_ENTRY_NAME(buf, name, len);
    return unlinkat(dir, buf, 0) == 0 ? 0 : oofsal_unlink_failed(dir, buf);
}

/* Removes the empty subdirectory `name` of the directory `dir`; NOT_DIR for a symbolic link. */
int64_t oofsal_remove_dir_at(int32_t dir, const char *name, size_t len) {
    OOFSAL_ENTRY_NAME(buf, name, len);
    return unlinkat(dir, buf, AT_REMOVEDIR) == 0 ? 0 : oofsal_rmdir_failed();
}

/* ---- environment ------------------------------------------------------------------------------------------- */

/* The command-line arguments, stored by the entry hook of `sal.env` (only in programs that use it). */
static int oofsal_argc;
static char **oofsal_argv;

void oofsal_set_args(int argc, char **argv) {
    oofsal_argc = argc;
    oofsal_argv = argv;
}

/* Whether the program runs on Windows, whose paths have other rules (`liboof/sal/ports/posix/fs.oof`). */
uint8_t oofsal_on_windows(void) { return 0; }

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
    /* an empty name has no variable (and an empty slice may have no address, which memchr must not be given) */
    if (name_len == 0 || name_len >= sizeof buf || memchr(name, 0, name_len) || memchr(name, '=', name_len)) {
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

/* ---- processes --------------------------------------------------------------------------------------------- */

/* Starts the program `argv[0]` (searched in PATH like a shell does) with the `argc` arguments in `argv_buf`, each
 * terminated by a zero byte. `pipes` (bit 0: standard input, 1: output, 2: error) selects the streams connected to
 * new pipes; the parent's ends are stored in `fds[0..3]` (-1 for an inherited stream) and are closed on exec.
 * Returns the process id. */
int64_t oofsal_spawn(const char *argv_buf, size_t len, size_t argc, uint8_t pipes, int32_t *fds) {
    if (argc == 0 || len == 0 || argv_buf[len - 1] != 0) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    char **argv = malloc((argc + 1) * sizeof(char *));
    if (!argv) {
        return -(int64_t)OOFSAL_EOTHER;
    }
    const char *p = argv_buf;
    for (size_t i = 0; i < argc; i++) {
        if (p >= argv_buf + len) {
            free(argv);
            return -(int64_t)OOFSAL_EINVALID;
        }
        argv[i] = (char *)p;
        p += strlen(p) + 1;
    }
    argv[argc] = NULL;
    int ends[3][2] = {{-1, -1}, {-1, -1}, {-1, -1}};
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    int err = 0;
    for (int s = 0; s < 3 && !err; s++) {
        if (!(pipes & (1 << s))) {
            continue;
        }
        if (pipe(ends[s]) < 0) {
            err = errno;
            break;
        }
        /* the child's end: the read end for its standard input, the write end for its output */
        int child = s == 0 ? ends[s][0] : ends[s][1];
        int parent = s == 0 ? ends[s][1] : ends[s][0];
        fcntl(parent, F_SETFD, FD_CLOEXEC);
        posix_spawn_file_actions_adddup2(&actions, child, s);
        posix_spawn_file_actions_addclose(&actions, child);
        posix_spawn_file_actions_addclose(&actions, parent);
    }
    pid_t pid = -1;
    fflush(stdout); /* the child must not repeat buffered output */
    if (!err) {
        err = posix_spawnp(&pid, argv[0], &actions, NULL, argv, environ);
    }
    posix_spawn_file_actions_destroy(&actions);
    free(argv);
    for (int s = 0; s < 3; s++) {
        int child = s == 0 ? ends[s][0] : ends[s][1];
        int parent = s == 0 ? ends[s][1] : ends[s][0];
        if (child >= 0) {
            close(child);
        }
        if (err && parent >= 0) {
            close(parent);
            parent = -1;
        }
        fds[s] = parent;
    }
    return err ? -(int64_t)oofrt_error_code(err) : (int64_t)pid;
}

/* Waits for the process `pid` to end; stores how it ended in `*kind` (0: exited, 1: killed by a signal) and its exit
 * status or signal number in `*code`. Unlike the other helpers it retries after an interruption by a signal: the
 * linear handle of the process is consumed by the wait, so the process must be reaped. */
int64_t oofsal_wait(int32_t pid, uint8_t *kind, int32_t *code) {
    int status;
    while (waitpid((pid_t)pid, &status, 0) < 0) {
        if (errno != EINTR) {
            return oofsal_fail();
        }
    }
    if (WIFSIGNALED(status)) {
        *kind = 1;
        *code = WTERMSIG(status);
    } else {
        *kind = 0;
        *code = WEXITSTATUS(status);
    }
    return 0;
}
