/* Helpers of the SAL port (liboof/sal/ports/posix/) for Windows 10 and later: the functions of sal_posix.c, which see for
 * the conventions, with the same names, arguments and results. The file is compiled only into programs that call one of them.
 *
 * - Paths and names are UTF-8 with `/` in oof programs and UTF-16 in the system; paths handed out have `/`, which the
 *   system accepts as well.
 * - File descriptors are those of the C library, whose table maps them to handles; everything else uses the handles.
 * - A file has no permission bits, only the attribute "read-only", and its owner is no number.
 *
 * Nothing checks what the library promises about these functions: one that keeps a pointer it is given must be declared
 * without `@noescape` in liboof; tests/liboof.rs lists those and says what else the compiler assumes about them. */

#define _WIN32_WINNT 0x0A00 /* Windows 10: the functions that the headers declare */
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <winternl.h>

#include <bcrypt.h>
#include <fcntl.h>
#include <io.h>
#include <shellapi.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>
#include <winioctl.h>

#include "oofrt.h"

/* the longest path in UTF-16 units, with the terminating zero */
#define OOFSAL_PATH_UNITS 4096
/* the longest entry name in UTF-16 units, with the terminating zero */
#define OOFSAL_NAME_UNITS 256

/* ---- errors ------------------------------------------------------------------------------------------------ */

/* `-code` of the system error `e`. */
static int64_t oofsal_error(DWORD e) {
    switch (e) {
    case ERROR_FILE_NOT_FOUND:
    case ERROR_PATH_NOT_FOUND:
    case ERROR_INVALID_DRIVE:
    case ERROR_BAD_NETPATH:
    case ERROR_BAD_NET_NAME: return -(int64_t)OOFSAL_ENOT_FOUND;
    case ERROR_ACCESS_DENIED:
    case ERROR_PRIVILEGE_NOT_HELD:
    case ERROR_WRITE_PROTECT:
    case ERROR_CANNOT_MAKE: return -(int64_t)OOFSAL_EDENIED;
    case ERROR_FILE_EXISTS:
    case ERROR_ALREADY_EXISTS: return -(int64_t)OOFSAL_EEXISTS;
    case ERROR_DIRECTORY: return -(int64_t)OOFSAL_ENOT_DIR;
    case ERROR_DISK_FULL:
    case ERROR_HANDLE_DISK_FULL:
    case ERROR_DISK_QUOTA_EXCEEDED: return -(int64_t)OOFSAL_ENO_SPACE;
    case ERROR_INVALID_PARAMETER:
    case ERROR_INVALID_HANDLE:
    case ERROR_INVALID_NAME:
    case ERROR_BAD_PATHNAME:
    case ERROR_FILENAME_EXCED_RANGE:
    case ERROR_NEGATIVE_SEEK:
    case ERROR_NOT_A_REPARSE_POINT: return -(int64_t)OOFSAL_EINVALID;
    case ERROR_NOT_SUPPORTED:
    case ERROR_INVALID_FUNCTION:
    case ERROR_CALL_NOT_IMPLEMENTED: return -(int64_t)OOFSAL_EUNSUPPORTED;
    case ERROR_DIR_NOT_EMPTY: return -(int64_t)OOFSAL_ENOT_EMPTY;
    case ERROR_BROKEN_PIPE:
    case ERROR_NO_DATA: return -(int64_t)OOFSAL_EBROKEN_PIPE;
    case ERROR_SHARING_VIOLATION:
    case ERROR_LOCK_VIOLATION:
    case ERROR_BUSY: return -(int64_t)OOFSAL_EBUSY;
    case ERROR_TOO_MANY_OPEN_FILES: return -(int64_t)OOFSAL_ETOO_MANY;
    case ERROR_OPERATION_ABORTED: return -(int64_t)OOFSAL_EINTERRUPTED;
    default: return -(int64_t)OOFSAL_EOTHER;
    }
}

/* `-code` of the last error of the system. */
static int64_t oofsal_fail(void) { return oofsal_error(GetLastError()); }

/* ---- text -------------------------------------------------------------------------------------------------- */

/* Writes the UTF-8 text `p`/`len` into `out` (`cap` units) as UTF-16 with a terminating zero; its length, or -1 if it does
 * not fit, contains a zero byte or is not UTF-8. */
static int oofsal_wide(wchar_t *out, int cap, const char *p, size_t len) {
    if (len == 0) { /* an empty slice may have no address */
        out[0] = 0;
        return 0;
    }
    if (len > INT_MAX || memchr(p, 0, len)) {
        return -1;
    }
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, p, (int)len, out, cap - 1);
    if (n <= 0) {
        return -1;
    }
    out[n] = 0;
    return n;
}

/* Writes the UTF-16 text `p`/`units` into `out` (`cap` bytes) as UTF-8; its length, or `-OOFSAL_EINVALID` if it does not
 * fit. */
static int64_t oofsal_utf8(uint8_t *out, size_t cap, const wchar_t *p, int units) {
    if (units == 0) {
        return 0;
    }
    int n = WideCharToMultiByte(CP_UTF8, 0, p, units, (char *)out, cap > INT_MAX ? INT_MAX : (int)cap, NULL, NULL);
    return n > 0 ? n : -(int64_t)OOFSAL_EINVALID;
}

/* `oofsal_utf8` for a path, without the prefix `\\?\` of a long path and with `/` between its components. */
static int64_t oofsal_path_out(uint8_t *out, size_t cap, wchar_t *p, int units) {
    if (units >= 8 && !wcsncmp(p, L"\\\\?\\UNC\\", 8)) { /* \\?\UNC\server\share is \\server\share */
        p += 6;
        units -= 6;
        p[0] = L'\\';
    } else if (units >= 4 && (!wcsncmp(p, L"\\\\?\\", 4) || !wcsncmp(p, L"\\??\\", 4))) {
        p += 4;
        units -= 4;
    }
    for (int i = 0; i < units; i++) {
        if (p[i] == L'\\') {
            p[i] = L'/';
        }
    }
    return oofsal_utf8(out, cap, p, units);
}

static bool oofsal_is_separator(wchar_t c) { return c == L'/' || c == L'\\'; }

/* Writes the path `p`/`len` into `out` (`OOFSAL_PATH_UNITS`); false if it is not a path. A path too long for the older
 * functions of the system gets the form without a limit. */
static bool oofsal_path(wchar_t *out, const char *p, size_t len) {
    int n = oofsal_wide(out, OOFSAL_PATH_UNITS, p, len);
    if (n < 0) {
        return false;
    }
    /* the forms `\\?\` and `\\.\`: the system takes the rest as it is, so it must have no `/` */
    if (oofsal_is_separator(out[0]) && oofsal_is_separator(out[1]) && (out[2] == L'?' || out[2] == L'.') && oofsal_is_separator(out[3])) {
        for (wchar_t *c = out; *c; c++) {
            *c = *c == L'/' ? L'\\' : *c;
        }
        return true;
    }
    /* a directory needs room for a name of 12 units, so its limit is lower than that of a file; a path that does not start
     * at the root of a drive or share is resolved first */
    bool absolute = oofsal_is_separator(out[0]) ? oofsal_is_separator(out[1]) : out[0] && out[1] == L':' && oofsal_is_separator(out[2]);
    if ((DWORD)n + (absolute ? 0 : GetCurrentDirectoryW(0, NULL)) < MAX_PATH - 12) {
        return true;
    }
    wchar_t full[OOFSAL_PATH_UNITS];
    DWORD units = GetFullPathNameW(out, OOFSAL_PATH_UNITS, full, NULL);
    if (units == 0 || units + 8 >= OOFSAL_PATH_UNITS) {
        return false;
    }
    if (wcsncmp(full, L"\\\\.\\", 4) == 0) { /* a device such as `NUL` */
        wcscpy(out, full);
        return true;
    }
    bool share = full[0] == L'\\' && full[1] == L'\\';
    wcscpy(out, share ? L"\\\\?\\UNC\\" : L"\\\\?\\");
    wcscat(out, share ? full + 2 : full);
    return true;
}

#define OOFSAL_PATH(buf, p, len)                                                                                \
    wchar_t buf[OOFSAL_PATH_UNITS];                                                                             \
    if (!oofsal_path(buf, p, len)) return -(int64_t)OOFSAL_EINVALID

/* ---- files ------------------------------------------------------------------------------------------------- */

/* The open flags of liboof/sal/ports/posix/fs.oof (`OpenFlags`, one bit each). */
enum { OOFSAL_READ = 1, OOFSAL_WRITE = 2, OOFSAL_CREATE = 4, OOFSAL_TRUNCATE = 8, OOFSAL_APPEND = 16, OOFSAL_NEW = 32 };

/* other programs may read, write, rename and remove an open file, as on the other systems */
#define OOFSAL_SHARE (FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE)

static HANDLE oofsal_handle(int32_t fd) { return (HANDLE)_get_osfhandle(fd); }

/* A read or write at an offset moves the position of the file here, and it is moved back: the functions that use the position
 * of a file on a disk exclude each other. Copies of a descriptor share the position, so they share the lock, which
 * `oofsal_position_lock` gives for each descriptor. Other files (pipes, consoles) have no position, and may block. */
#define OOFSAL_POSITION_LOCKS 64
#define OOFSAL_DESCRIPTORS 8192 /* the C library has no more */
static SRWLOCK oofsal_position_locks[OOFSAL_POSITION_LOCKS];
static uint8_t oofsal_position_lock[OOFSAL_DESCRIPTORS];

/* The descriptor of `h`, which it owns from then on, with a position of its own; closes `h` on failure. */
static int64_t oofsal_descriptor(HANDLE h) {
    int fd = _open_osfhandle((intptr_t)h, _O_BINARY | _O_NOINHERIT);
    if (fd < 0) {
        CloseHandle(h);
        return -(int64_t)OOFSAL_ETOO_MANY;
    }
    if (fd < OOFSAL_DESCRIPTORS) {
        oofsal_position_lock[fd] = (uint8_t)(fd % OOFSAL_POSITION_LOCKS);
    }
    return fd;
}

/* Opens `path` as `flags` say; a created file is read-only if `mode` lets nobody write. */
int64_t oofsal_open(const char *path, size_t len, uint32_t flags, uint32_t mode) {
    OOFSAL_PATH(buf, path, len);
    DWORD access = 0;
    if ((flags & OOFSAL_READ) || !(flags & (OOFSAL_WRITE | OOFSAL_APPEND))) access |= GENERIC_READ;
    if (flags & OOFSAL_APPEND) {
        /* without the right to write elsewhere, every write goes to the end */
        access |= (FILE_GENERIC_WRITE & ~(DWORD)FILE_WRITE_DATA) | FILE_APPEND_DATA;
    } else if (flags & OOFSAL_WRITE) {
        access |= GENERIC_WRITE;
    }
    DWORD how = (flags & OOFSAL_NEW) ? CREATE_NEW : (flags & OOFSAL_CREATE) ? OPEN_ALWAYS : OPEN_EXISTING;
    DWORD attributes = (mode & 0222) ? FILE_ATTRIBUTE_NORMAL : FILE_ATTRIBUTE_READONLY;
    HANDLE h = CreateFileW(buf, access, OOFSAL_SHARE, NULL, how, attributes, NULL);
    if (h == INVALID_HANDLE_VALUE) {
        DWORD e = GetLastError();
        DWORD found = GetFileAttributesW(buf);
        if (e == ERROR_ACCESS_DENIED && found != INVALID_FILE_ATTRIBUTES && (found & FILE_ATTRIBUTE_DIRECTORY)) {
            return -(int64_t)((flags & OOFSAL_NEW) ? OOFSAL_EEXISTS : OOFSAL_EIS_DIR);
        }
        return oofsal_error(e);
    }
    if (flags & OOFSAL_TRUNCATE) {
        FILE_END_OF_FILE_INFO end = {{.QuadPart = 0}};
        if (!SetFileInformationByHandle(h, FileEndOfFileInfo, &end, sizeof end)) {
            int64_t failed = oofsal_fail();
            CloseHandle(h);
            return failed;
        }
    }
    return oofsal_descriptor(h);
}


/* The lock of the position of `h`, taken; NULL if it has none. */
static SRWLOCK *oofsal_lock_position(int32_t fd, HANDLE h) {
    if (GetFileType(h) != FILE_TYPE_DISK) {
        return NULL;
    }
    SRWLOCK *lock = &oofsal_position_locks[fd >= 0 && fd < OOFSAL_DESCRIPTORS ? oofsal_position_lock[fd] : 0];
    AcquireSRWLockExclusive(lock);
    return lock;
}

static void oofsal_unlock_position(SRWLOCK *lock) {
    if (lock) {
        ReleaseSRWLockExclusive(lock);
    }
}

/* the most bytes of one transfer: its size is a DWORD */
static DWORD oofsal_transfer(size_t len) { return len > 0x40000000 ? 0x40000000 : (DWORD)len; }

/* `-code` of the error `e` of a transfer: a file that was not opened for it is no valid argument, as on the other systems. */
static int64_t oofsal_transfer_error(DWORD e) { return e == ERROR_ACCESS_DENIED ? -(int64_t)OOFSAL_EINVALID : oofsal_error(e); }

/* The result of a transfer of `n` bytes that ended with the error `e` (0: none): the end of a file or pipe is no error. */
static int64_t oofsal_read_result(DWORD e, DWORD n) {
    return e == 0 || e == ERROR_HANDLE_EOF || e == ERROR_BROKEN_PIPE ? (int64_t)n : oofsal_transfer_error(e);
}

int64_t oofsal_read(int32_t fd, uint8_t *buf, size_t len) {
    HANDLE h = oofsal_handle(fd);
    SRWLOCK *lock = oofsal_lock_position(fd, h);
    DWORD n = 0, e;
    do {
        e = ReadFile(h, buf, oofsal_transfer(len), &n, NULL) ? 0 : GetLastError();
    } while (e == 0 && n == 0 && len > 0 && !oofrt_read_ended(h));
    oofsal_unlock_position(lock);
    return oofsal_read_result(e, n);
}

int64_t oofsal_write(int32_t fd, const uint8_t *bytes, size_t len) {
    HANDLE h = oofsal_handle(fd);
    SRWLOCK *lock = oofsal_lock_position(fd, h);
    DWORD n = 0, e = WriteFile(h, bytes, oofsal_transfer(len), &n, NULL) ? 0 : GetLastError();
    oofsal_unlock_position(lock);
    return e ? oofsal_transfer_error(e) : (int64_t)n;
}

/* `whence`: 0 from the start, 1 from the current position, 2 from the end. */
int64_t oofsal_seek(int32_t fd, int64_t offset, int32_t whence) {
    HANDLE h = oofsal_handle(fd);
    SRWLOCK *lock = oofsal_lock_position(fd, h);
    if (!lock) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    LARGE_INTEGER by = {.QuadPart = offset}, at;
    DWORD from = whence == 0 ? FILE_BEGIN : whence == 1 ? FILE_CURRENT : FILE_END;
    DWORD e = SetFilePointerEx(h, by, &at, from) ? 0 : GetLastError();
    oofsal_unlock_position(lock);
    return e ? oofsal_error(e) : at.QuadPart;
}

/* Reads or writes `len` bytes at most at the offset `offset`; the file position does not change. */
static int64_t oofsal_transfer_at(int32_t fd, uint8_t *buf, size_t len, uint64_t offset, bool write) {
    if (offset > (uint64_t)INT64_MAX) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    HANDLE h = oofsal_handle(fd);
    SRWLOCK *lock = oofsal_lock_position(fd, h);
    if (!lock) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    LARGE_INTEGER none = {.QuadPart = 0}, position;
    DWORD n = 0, e = 0;
    if (!SetFilePointerEx(h, none, &position, FILE_CURRENT)) {
        e = GetLastError();
    } else {
        OVERLAPPED at = {.Offset = (DWORD)offset, .OffsetHigh = (DWORD)(offset >> 32)};
        DWORD count = oofsal_transfer(len);
        if (!(write ? WriteFile(h, buf, count, &n, &at) : ReadFile(h, buf, count, &n, &at))) {
            e = GetLastError();
        }
        SetFilePointerEx(h, position, NULL, FILE_BEGIN);
    }
    oofsal_unlock_position(lock);
    if (write) {
        return e ? oofsal_transfer_error(e) : (int64_t)n;
    }
    return oofsal_read_result(e, n);
}

int64_t oofsal_read_at(int32_t fd, uint8_t *buf, size_t len, uint64_t offset) {
    return oofsal_transfer_at(fd, buf, len, offset, false);
}

int64_t oofsal_write_at(int32_t fd, const uint8_t *bytes, size_t len, uint64_t offset) {
    return oofsal_transfer_at(fd, (uint8_t *)bytes, len, offset, true);
}

/* Writes the data of `fd` and its metadata through to the storage device. */
int64_t oofsal_sync(int32_t fd, uint8_t all) {
    (void)all;
    return FlushFileBuffers(oofsal_handle(fd)) ? 0 : oofsal_fail();
}

/* Truncates or extends the file `fd` to `len` bytes; new bytes read as zero. */
int64_t oofsal_set_len(int32_t fd, uint64_t len) {
    if (len > (uint64_t)INT64_MAX) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    FILE_END_OF_FILE_INFO end = {{.QuadPart = (LONGLONG)len}};
    return SetFileInformationByHandle(oofsal_handle(fd), FileEndOfFileInfo, &end, sizeof end) ? 0 : oofsal_fail();
}

/* The attributes `now` with "read-only" set as the permission bits `mode` say. */
static DWORD oofsal_attributes(DWORD now, uint32_t mode) {
    DWORD kept = now & ~(DWORD)(FILE_ATTRIBUTE_READONLY | FILE_ATTRIBUTE_NORMAL);
    DWORD next = (mode & 0222) ? kept : kept | FILE_ATTRIBUTE_READONLY;
    return next ? next : FILE_ATTRIBUTE_NORMAL;
}

int64_t oofsal_set_fd_permissions(int32_t fd, uint32_t mode) {
    HANDLE h = oofsal_handle(fd);
    FILE_BASIC_INFO info;
    if (!GetFileInformationByHandleEx(h, FileBasicInfo, &info, sizeof info)) {
        return oofsal_fail();
    }
    info.FileAttributes = oofsal_attributes(info.FileAttributes, mode);
    return SetFileInformationByHandle(h, FileBasicInfo, &info, sizeof info) ? 0 : oofsal_fail();
}

/* A new descriptor for the open file `fd`: both share the position. */
int64_t oofsal_duplicate(int32_t fd) {
    HANDLE self = GetCurrentProcess(), copy;
    if (!DuplicateHandle(self, oofsal_handle(fd), self, &copy, 0, FALSE, DUPLICATE_SAME_ACCESS)) {
        return oofsal_fail();
    }
    int64_t fd2 = oofsal_descriptor(copy);
    if (fd2 >= 0 && fd2 < OOFSAL_DESCRIPTORS && fd >= 0 && fd < OOFSAL_DESCRIPTORS) {
        oofsal_position_lock[fd2] = oofsal_position_lock[fd];
    }
    return fd2;
}

/* The system has no such copy between open files: the caller copies through a buffer. */
int64_t oofsal_copy_range(int32_t from, int32_t to, size_t len) {
    (void)from;
    (void)to;
    (void)len;
    return -(int64_t)OOFSAL_EUNSUPPORTED;
}

int64_t oofsal_close(int32_t fd) { return _close(fd) < 0 ? -(int64_t)OOFSAL_EINVALID : 0; }

/* The kinds of `FileKind` in liboof/sal/ports/posix/fs.oof. */
enum { OOFSAL_KIND_OTHER = 0, OOFSAL_KIND_FILE = 1, OOFSAL_KIND_DIR = 2, OOFSAL_KIND_SYMLINK = 3 };

/* The kind of a file with the attributes `attributes` and, if it is a reparse point, the tag `tag`. A junction leads to
 * another directory like a symbolic link and counts as one: nothing that must stay in a directory follows it. */
static uint8_t oofsal_kind(DWORD attributes, DWORD tag) {
    if ((attributes & FILE_ATTRIBUTE_REPARSE_POINT) && (tag == IO_REPARSE_TAG_SYMLINK || tag == IO_REPARSE_TAG_MOUNT_POINT)) {
        return OOFSAL_KIND_SYMLINK;
    }
    if (attributes & FILE_ATTRIBUTE_DIRECTORY) return OOFSAL_KIND_DIR;
    return attributes & FILE_ATTRIBUTE_DEVICE ? OOFSAL_KIND_OTHER : OOFSAL_KIND_FILE;
}

/* The kind of the open file `h`. */
static uint8_t oofsal_kind_of(HANDLE h) {
    FILE_ATTRIBUTE_TAG_INFO info;
    if (GetFileType(h) != FILE_TYPE_DISK || !GetFileInformationByHandleEx(h, FileAttributeTagInfo, &info, sizeof info)) {
        return OOFSAL_KIND_OTHER;
    }
    return oofsal_kind(info.FileAttributes, info.ReparseTag);
}

/* the seconds from 1601, where the times of the system start, to 1970 */
#define OOFSAL_EPOCH_S 11644473600LL

/* Stores the metadata of the open file `h`, see `oofsal_metadata` in sal_posix.c. */
static int64_t oofsal_metadata(HANDLE h, uint64_t *size, uint8_t *kind, uint32_t *permissions, int64_t *mtime_s,
                               uint32_t *mtime_ns, uint32_t *uid, uint32_t *gid) {
    *size = 0;
    *kind = oofsal_kind_of(h);
    *permissions = 0666;
    *mtime_s = 0;
    *mtime_ns = 0;
    *uid = 0;
    *gid = 0;
    if (GetFileType(h) != FILE_TYPE_DISK) {
        return 0;
    }
    BY_HANDLE_FILE_INFORMATION info;
    if (!GetFileInformationByHandle(h, &info)) {
        return oofsal_fail();
    }
    *size = (uint64_t)info.nFileSizeHigh << 32 | info.nFileSizeLow;
    *permissions = (info.dwFileAttributes & FILE_ATTRIBUTE_READONLY) ? 0444 : 0666;
    if (*kind == OOFSAL_KIND_DIR) {
        *permissions = 0777; /* the attribute does not keep anyone from writing into a directory */
    }
    /* in steps of 100 ns */
    uint64_t t = (uint64_t)info.ftLastWriteTime.dwHighDateTime << 32 | info.ftLastWriteTime.dwLowDateTime;
    *mtime_s = (int64_t)(t / 10000000) - OOFSAL_EPOCH_S;
    *mtime_ns = (uint32_t)(t % 10000000) * 100;
    return 0;
}

/* Opens `path`, also a directory, with the rights `access`; a symbolic link itself with `nofollow`. */
static HANDLE oofsal_open_any(const wchar_t *path, DWORD access, bool nofollow) {
    DWORD flags = FILE_FLAG_BACKUP_SEMANTICS | (nofollow ? FILE_FLAG_OPEN_REPARSE_POINT : 0);
    return CreateFileW(path, access, OOFSAL_SHARE, NULL, OPEN_EXISTING, flags, NULL);
}

int64_t oofsal_stat(const char *path, size_t len, uint8_t nofollow, uint64_t *size, uint8_t *kind,
                    uint32_t *permissions, int64_t *mtime_s, uint32_t *mtime_ns, uint32_t *uid, uint32_t *gid) {
    OOFSAL_PATH(buf, path, len);
    HANDLE h = oofsal_open_any(buf, FILE_READ_ATTRIBUTES, nofollow != 0);
    if (h == INVALID_HANDLE_VALUE) {
        return oofsal_fail();
    }
    int64_t result = oofsal_metadata(h, size, kind, permissions, mtime_s, mtime_ns, uid, gid);
    CloseHandle(h);
    return result;
}

int64_t oofsal_fstat(int32_t fd, uint64_t *size, uint8_t *kind, uint32_t *permissions, int64_t *mtime_s,
                     uint32_t *mtime_ns, uint32_t *uid, uint32_t *gid) {
    return oofsal_metadata(oofsal_handle(fd), size, kind, permissions, mtime_s, mtime_ns, uid, gid);
}

/* Users and groups have no numbers here. */
int64_t oofsal_user_name(uint32_t uid, uint8_t *out, size_t cap) {
    (void)uid;
    memset(out, 0, cap);
    return -(int64_t)OOFSAL_EUNSUPPORTED;
}

int64_t oofsal_group_name(uint32_t gid, uint8_t *out, size_t cap) { return oofsal_user_name(gid, out, cap); }

int64_t oofsal_set_permissions(const char *path, size_t len, uint32_t mode) {
    OOFSAL_PATH(buf, path, len);
    DWORD now = GetFileAttributesW(buf);
    if (now == INVALID_FILE_ATTRIBUTES) {
        return oofsal_fail();
    }
    return SetFileAttributesW(buf, oofsal_attributes(now, mode)) ? 0 : oofsal_fail();
}

/* Whether the target `target` of a link at `link` is a directory now: links to directories are of another kind here. */
static bool oofsal_links_to_dir(const wchar_t *target, const wchar_t *link) {
    wchar_t path[OOFSAL_PATH_UNITS] = L"";
    bool relative = target[0] != L'\\' && target[0] != L'/' && !(target[0] && target[1] == L':');
    if (relative) { /* relative to the directory of the link */
        size_t dir = wcslen(link);
        while (dir > 0 && link[dir - 1] != L'\\' && link[dir - 1] != L'/') {
            dir--;
        }
        if (dir + wcslen(target) >= OOFSAL_PATH_UNITS) {
            return false;
        }
        wmemcpy(path, link, dir);
        path[dir] = 0;
    }
    wcscat(path, target);
    DWORD attributes = GetFileAttributesW(path);
    return attributes != INVALID_FILE_ATTRIBUTES && (attributes & FILE_ATTRIBUTE_DIRECTORY);
}

/* Creates the symbolic link `link` pointing to `target`. The system allows it to administrators and in developer mode;
 * DENIED otherwise. */
int64_t oofsal_symlink(const char *target, size_t target_len, const char *link, size_t link_len) {
    wchar_t to[OOFSAL_PATH_UNITS];
    if (oofsal_wide(to, OOFSAL_PATH_UNITS, target, target_len) <= 0) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    OOFSAL_PATH(at, link, link_len);
    for (wchar_t *c = to; *c; c++) { /* links are resolved only with this separator */
        if (*c == L'/') *c = L'\\';
    }
    DWORD flags = SYMBOLIC_LINK_FLAG_ALLOW_UNPRIVILEGED_CREATE;
    if (oofsal_links_to_dir(to, at)) {
        flags |= SYMBOLIC_LINK_FLAG_DIRECTORY;
    }
    return CreateSymbolicLinkW(at, to, flags) ? 0 : oofsal_fail();
}

int64_t oofsal_hard_link(const char *target, size_t target_len, const char *link, size_t link_len) {
    OOFSAL_PATH(a, target, target_len);
    OOFSAL_PATH(b, link, link_len);
    return CreateHardLinkW(b, a, NULL) ? 0 : oofsal_fail();
}

/* The data of a symbolic link or junction (declared only in the headers for drivers): the names lie behind it, at offsets in
 * bytes; those of a symbolic link after another word of flags. */
typedef struct {
    ULONG tag;
    USHORT length, reserved;
    USHORT target_at, target_length, print_at, print_length;
} oofsal_reparse;

int64_t oofsal_read_link(const char *path, size_t len, uint8_t *out, size_t cap) {
    OOFSAL_PATH(buf, path, len);
    HANDLE h = oofsal_open_any(buf, 0, true);
    if (h == INVALID_HANDLE_VALUE) {
        return oofsal_fail();
    }
    _Alignas(oofsal_reparse) uint8_t data[MAXIMUM_REPARSE_DATA_BUFFER_SIZE];
    DWORD n = 0;
    BOOL ok = DeviceIoControl(h, FSCTL_GET_REPARSE_POINT, NULL, 0, data, sizeof data, &n, NULL);
    int64_t failed = ok ? 0 : oofsal_fail();
    CloseHandle(h);
    if (!ok) {
        return failed;
    }
    const oofsal_reparse *link = (const oofsal_reparse *)data;
    size_t names = sizeof *link;
    if (link->tag == IO_REPARSE_TAG_SYMLINK) {
        names += sizeof(ULONG);
    } else if (link->tag != IO_REPARSE_TAG_MOUNT_POINT) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    /* the name to show, else the one the system resolves */
    bool shown = link->print_length != 0;
    size_t at = names + (shown ? link->print_at : link->target_at), length = shown ? link->print_length : link->target_length;
    if (at + length > n) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    return oofsal_path_out(out, cap, (wchar_t *)(data + at), (int)(length / sizeof(wchar_t)));
}

/* Copies the absolute path of `path` without symbolic links, `.` and `..` into `out`; returns its length. */
int64_t oofsal_real_path(const char *path, size_t len, uint8_t *out, size_t cap) {
    OOFSAL_PATH(buf, path, len);
    HANDLE h = oofsal_open_any(buf, 0, false);
    if (h == INVALID_HANDLE_VALUE) {
        return oofsal_fail();
    }
    DWORD n = GetFinalPathNameByHandleW(h, buf, OOFSAL_PATH_UNITS, FILE_NAME_NORMALIZED);
    int64_t failed = n ? -(int64_t)OOFSAL_EINVALID : oofsal_fail();
    CloseHandle(h);
    return n == 0 || n >= OOFSAL_PATH_UNITS ? failed : oofsal_path_out(out, cap, buf, (int)n);
}

/* Removes the open file or empty directory `h`: its name is gone at once, also while others have it open. File systems
 * without this kind of removal (and older systems) remove it when the last handle is closed. */
static int64_t oofsal_remove_open(HANDLE h) {
    /* FILE_DISPOSITION_FLAG_DELETE | _POSIX_SEMANTICS | _IGNORE_READONLY_ATTRIBUTE; the class FileDispositionInfoEx */
    struct { DWORD flags; } now = {0x1 | 0x2 | 0x10};
    if (SetFileInformationByHandle(h, (FILE_INFO_BY_HANDLE_CLASS)21, &now, sizeof now)) {
        return 0;
    }
    if (GetLastError() == ERROR_DIR_NOT_EMPTY) {
        return -(int64_t)OOFSAL_ENOT_EMPTY;
    }
    FILE_DISPOSITION_INFO later = {TRUE};
    return SetFileInformationByHandle(h, FileDispositionInfo, &later, sizeof later) ? 0 : oofsal_fail();
}

/* Removes the entry `h` (closed here), which was opened with the right to delete, not through a link: a directory if `dir`,
 * else anything but a directory. */
static int64_t oofsal_remove_entry(HANDLE h, bool dir) {
    bool is_dir = oofsal_kind_of(h) == OOFSAL_KIND_DIR;
    int64_t result = is_dir == dir ? oofsal_remove_open(h) : -(int64_t)(dir ? OOFSAL_ENOT_DIR : OOFSAL_EIS_DIR);
    CloseHandle(h);
    return result;
}

static int64_t oofsal_remove_path(const char *path, size_t len, bool dir) {
    OOFSAL_PATH(buf, path, len);
    HANDLE h = oofsal_open_any(buf, DELETE | FILE_READ_ATTRIBUTES, true);
    return h == INVALID_HANDLE_VALUE ? oofsal_fail() : oofsal_remove_entry(h, dir);
}

/* Removes a file (or a symbolic link itself); IS_DIR for a directory. */
int64_t oofsal_remove_file(const char *path, size_t len) { return oofsal_remove_path(path, len, false); }

/* Removes an empty directory. */
int64_t oofsal_remove_dir(const char *path, size_t len) { return oofsal_remove_path(path, len, true); }

int64_t oofsal_rename(const char *from, size_t from_len, const char *to, size_t to_len) {
    OOFSAL_PATH(a, from, from_len);
    OOFSAL_PATH(b, to, to_len);
    return MoveFileExW(a, b, MOVEFILE_REPLACE_EXISTING) ? 0 : oofsal_fail();
}

int64_t oofsal_create_dir(const char *path, size_t len) {
    OOFSAL_PATH(buf, path, len);
    return CreateDirectoryW(buf, NULL) ? 0 : oofsal_fail();
}

/* Whether `fd` can be read without blocking (data, the end, or an error to report). */
static bool oofsal_readable(HANDLE h) {
    DWORD ready = 0;
    return GetFileType(h) != FILE_TYPE_PIPE || !PeekNamedPipe(h, NULL, 0, NULL, &ready, NULL) || ready > 0;
}

/* Waits until `a` or `b` can be read without blocking: bit 0 for `a`, bit 1 for `b`. The system cannot wait for pipes: they
 * are looked at again and again, at most 10 ms apart. */
int64_t oofsal_wait_readable(int32_t a, int32_t b) {
    HANDLE x = oofsal_handle(a), y = oofsal_handle(b);
    for (DWORD pause = 0;; pause = pause < 10 ? pause + 1 : 10) {
        int64_t ready = (oofsal_readable(x) ? 1 : 0) | (oofsal_readable(y) ? 2 : 0);
        if (ready) {
            return ready;
        }
        Sleep(pause);
    }
}

/* ---- directories ------------------------------------------------------------------------------------------- */

/* A stream over the entries of an open directory: a buffer of entries and the place of the next one in it. */
typedef struct {
    HANDLE dir;
    bool started, more;
    size_t next;
    _Alignas(8) uint8_t entries[16 * 1024];
} oofsal_stream;

/* A stream over the directory `h`, which it owns (closed here on failure); stores it in `*out`. */
static int64_t oofsal_stream_open(HANDLE h, void **out) {
    oofsal_stream *s = malloc(sizeof *s);
    if (!s) {
        CloseHandle(h);
        return -(int64_t)OOFSAL_EOTHER;
    }
    s->dir = h;
    s->started = s->more = false;
    s->next = 0;
    *out = s;
    return 0;
}

int64_t oofsal_open_dir(const char *path, size_t len, void **dir) {
    OOFSAL_PATH(buf, path, len);
    HANDLE h = oofsal_open_any(buf, FILE_LIST_DIRECTORY | FILE_READ_ATTRIBUTES, false);
    if (h == INVALID_HANDLE_VALUE) {
        return oofsal_fail();
    }
    if (oofsal_kind_of(h) != OOFSAL_KIND_DIR) {
        CloseHandle(h);
        return -(int64_t)OOFSAL_ENOT_DIR;
    }
    return oofsal_stream_open(h, dir);
}

int64_t oofsal_read_dir(void *dir, uint8_t *name, size_t cap, uint8_t *kind) {
    oofsal_stream *s = dir;
    for (;;) {
        if (!s->more) {
            /* the first call starts at the first entry, wherever an earlier listing of the handle stopped */
            FILE_INFO_BY_HANDLE_CLASS what = s->started ? FileFullDirectoryInfo : FileFullDirectoryRestartInfo;
            if (!GetFileInformationByHandleEx(s->dir, what, s->entries, sizeof s->entries)) {
                DWORD e = GetLastError();
                return e == ERROR_NO_MORE_FILES || e == ERROR_FILE_NOT_FOUND ? 0 : oofsal_error(e);
            }
            s->started = s->more = true;
            s->next = 0;
        }
        const FILE_FULL_DIR_INFO *e = (const FILE_FULL_DIR_INFO *)(s->entries + s->next);
        s->more = e->NextEntryOffset != 0;
        s->next += e->NextEntryOffset;
        int units = (int)(e->FileNameLength / sizeof(wchar_t));
        if ((units == 1 && e->FileName[0] == L'.') || (units == 2 && e->FileName[0] == L'.' && e->FileName[1] == L'.')) {
            continue;
        }
        /* for a reparse point, this field holds its tag */
        *kind = oofsal_kind(e->FileAttributes, e->EaSize);
        return oofsal_utf8(name, cap, e->FileName, units);
    }
}

int64_t oofsal_close_dir(void *dir) {
    oofsal_stream *s = dir;
    BOOL ok = CloseHandle(s->dir);
    int64_t failed = ok ? 0 : oofsal_fail();
    free(s);
    return failed;
}

/* ---- directory handles: entries opened and removed relative to an open directory -------------------------------- */

/* Opens the entry `name`/`len` of the open directory `dir` with the rights `access`, itself if it is a link; the options
 * `options` are those of `NtCreateFile`, the only function that opens relative to a handle. The name must be one component:
 * such a name never leaves the directory. Returns 0 or a negative code. */
static int64_t oofsal_open_entry(int32_t dir, const char *name, size_t len, ACCESS_MASK access, ULONG options, HANDLE *out) {
    wchar_t wide[OOFSAL_NAME_UNITS];
    int units = oofsal_wide(wide, OOFSAL_NAME_UNITS, name, len);
    /* `:` would name a stream of the file */
    if (units <= 0 || wcspbrk(wide, L"/\\:") || !wcscmp(wide, L".") || !wcscmp(wide, L"..")) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    UNICODE_STRING text = {(USHORT)(units * sizeof(wchar_t)), (USHORT)(units * sizeof(wchar_t)), wide};
    OBJECT_ATTRIBUTES what;
    InitializeObjectAttributes(&what, &text, OBJ_CASE_INSENSITIVE, oofsal_handle(dir), NULL);
    IO_STATUS_BLOCK status;
    ULONG always = FILE_SYNCHRONOUS_IO_NONALERT | FILE_OPEN_REPARSE_POINT | FILE_OPEN_FOR_BACKUP_INTENT;
    NTSTATUS failed = NtCreateFile(out, access | FILE_READ_ATTRIBUTES | SYNCHRONIZE, &what, &status, NULL, 0, OOFSAL_SHARE,
                                   FILE_OPEN, options | always, NULL, 0);
    return failed < 0 ? oofsal_error(RtlNtStatusToDosError(failed)) : 0;
}

/* The descriptor of the directory `h`; NOT_DIR (and `h` closed) if it is none, or a link. */
static int64_t oofsal_dir_descriptor(HANDLE h) {
    if (oofsal_kind_of(h) != OOFSAL_KIND_DIR) {
        CloseHandle(h);
        return -(int64_t)OOFSAL_ENOT_DIR;
    }
    return oofsal_descriptor(h);
}

/* the rights of a directory handle */
#define OOFSAL_DIR_ACCESS (FILE_LIST_DIRECTORY | FILE_TRAVERSE | FILE_READ_ATTRIBUTES)

int64_t oofsal_open_dir_handle(const char *path, size_t len) {
    OOFSAL_PATH(buf, path, len);
    HANDLE h = oofsal_open_any(buf, OOFSAL_DIR_ACCESS | SYNCHRONIZE, true);
    return h == INVALID_HANDLE_VALUE ? oofsal_fail() : oofsal_dir_descriptor(h);
}

int64_t oofsal_open_dir_at(int32_t dir, const char *name, size_t len) {
    HANDLE h;
    int64_t failed = oofsal_open_entry(dir, name, len, OOFSAL_DIR_ACCESS, 0, &h);
    return failed ? failed : oofsal_dir_descriptor(h);
}

int64_t oofsal_list_dir_at(int32_t dir, void **stream) {
    HANDLE self = GetCurrentProcess(), copy;
    if (!DuplicateHandle(self, oofsal_handle(dir), self, &copy, 0, FALSE, DUPLICATE_SAME_ACCESS)) {
        return oofsal_fail();
    }
    return oofsal_stream_open(copy, stream);
}

int64_t oofsal_remove_file_at(int32_t dir, const char *name, size_t len) {
    HANDLE h;
    int64_t failed = oofsal_open_entry(dir, name, len, DELETE, 0, &h);
    return failed ? failed : oofsal_remove_entry(h, false);
}

int64_t oofsal_remove_dir_at(int32_t dir, const char *name, size_t len) {
    HANDLE h;
    int64_t failed = oofsal_open_entry(dir, name, len, DELETE, 0, &h);
    return failed ? failed : oofsal_remove_entry(h, true);
}

/* ---- environment ------------------------------------------------------------------------------------------- */

/* The UTF-8 text of the UTF-16 text `text` on the heap (never freed), or NULL. */
static char *oofsal_text(const wchar_t *text) {
    int n = WideCharToMultiByte(CP_UTF8, 0, text, -1, NULL, 0, NULL, NULL);
    char *out = n > 0 ? malloc((size_t)n) : NULL;
    if (out) {
        WideCharToMultiByte(CP_UTF8, 0, text, -1, out, n, NULL, NULL);
    }
    return out;
}

/* The command-line arguments as UTF-8, stored by the entry hook of `sal.env` (only in programs that use it). */
static size_t oofsal_argc;
static char **oofsal_argv;

/* The arguments of `main` are in the code page of the system, which lacks most characters: they are read again. */
void oofsal_set_args(int argc, char **argv) {
    oofsal_argc = argc > 0 ? (size_t)argc : 0;
    oofsal_argv = argv;
    int count = 0;
    wchar_t **wide = CommandLineToArgvW(GetCommandLineW(), &count);
    char **texts = wide ? calloc((size_t)count + 1, sizeof *texts) : NULL;
    if (!texts) {
        return;
    }
    for (int i = 0; i < count; i++) {
        texts[i] = oofsal_text(wide[i]);
        if (!texts[i]) {
            return;
        }
    }
    LocalFree(wide);
    oofsal_argc = (size_t)count;
    oofsal_argv = texts;
}

/* Whether the program runs on Windows, whose paths have other rules (`liboof/sal/ports/posix/fs.oof`). */
uint8_t oofsal_on_windows(void) { return 1; }

size_t oofsal_arg_count(void) { return oofsal_argc; }

const char *oofsal_arg(size_t i, size_t *len) {
    const char *a = oofsal_argv[i];
    *len = strlen(a);
    return a;
}

/* The values handed out by `oofsal_var`, which live as long as the program: one block per value of a variable. */
typedef struct oofsal_value {
    struct oofsal_value *next;
    char *text;
} oofsal_value;

static oofsal_value *oofsal_values;
static SRWLOCK oofsal_values_lock = SRWLOCK_INIT;

/* The text equal to `text` among the values handed out, which takes over `text`; NULL without memory. */
static const char *oofsal_keep_value(char *text) {
    AcquireSRWLockExclusive(&oofsal_values_lock);
    oofsal_value *v = oofsal_values;
    while (v && strcmp(v->text, text)) {
        v = v->next;
    }
    if (v) {
        free(text);
    } else if ((v = malloc(sizeof *v))) {
        *v = (oofsal_value){oofsal_values, text};
        oofsal_values = v;
    } else {
        free(text);
    }
    ReleaseSRWLockExclusive(&oofsal_values_lock);
    return v ? v->text : NULL;
}

const char *oofsal_var(const char *name, size_t name_len, size_t *len) {
    wchar_t wide[32768]; /* the longest name */
    if (oofsal_wide(wide, 32768, name, name_len) <= 0 || wcschr(wide, L'=')) {
        return NULL;
    }
    wchar_t *value = NULL;
    DWORD cap = 0, n;
    /* the value may grow between two calls */
    SetLastError(ERROR_SUCCESS);
    while ((n = GetEnvironmentVariableW(wide, value, cap)) >= cap && n > 0) {
        free(value);
        cap = n + 1;
        value = malloc(cap * sizeof *value);
        if (!value) {
            return NULL;
        }
        SetLastError(ERROR_SUCCESS);
    }
    if (n == 0 && GetLastError() == ERROR_ENVVAR_NOT_FOUND) {
        free(value);
        return NULL;
    }
    char *text = oofsal_text(n ? value : L"");
    free(value);
    const char *kept = text ? oofsal_keep_value(text) : NULL;
    if (kept) {
        *len = strlen(kept);
    }
    return kept;
}

int64_t oofsal_current_dir(uint8_t *buf, size_t cap) {
    wchar_t dir[OOFSAL_PATH_UNITS];
    DWORD n = GetCurrentDirectoryW(OOFSAL_PATH_UNITS, dir);
    if (n == 0) {
        return oofsal_fail();
    }
    return n >= OOFSAL_PATH_UNITS ? -(int64_t)OOFSAL_EINVALID : oofsal_path_out(buf, cap, dir, (int)n);
}

/* ---- time -------------------------------------------------------------------------------------------------- */

int64_t oofsal_clock(uint8_t monotonic) {
    if (monotonic) {
        LARGE_INTEGER ticks, rate;
        QueryPerformanceCounter(&ticks);
        QueryPerformanceFrequency(&rate);
        /* seconds and rest apart: the product would not fit */
        return ticks.QuadPart / rate.QuadPart * 1000000000 + ticks.QuadPart % rate.QuadPart * 1000000000 / rate.QuadPart;
    }
    FILETIME now;
    GetSystemTimePreciseAsFileTime(&now);
    int64_t steps = (int64_t)((uint64_t)now.dwHighDateTime << 32 | now.dwLowDateTime);
    return (steps - OOFSAL_EPOCH_S * 10000000) * 100;
}

/* Sleeps `ns` nanoseconds, in steps of 100 ns where the system has precise timers (Windows 10 1803), else of 1 ms. */
int64_t oofsal_sleep(uint64_t ns) {
    /* CREATE_WAITABLE_TIMER_HIGH_RESOLUTION */
    HANDLE timer = CreateWaitableTimerExW(NULL, NULL, 0x2, TIMER_ALL_ACCESS);
    LARGE_INTEGER due = {.QuadPart = -(LONGLONG)(ns / 100 + (ns % 100 != 0))}; /* negative: from now on */
    bool waited = timer && SetWaitableTimer(timer, &due, 0, NULL, NULL, FALSE)
                  && WaitForSingleObject(timer, INFINITE) == WAIT_OBJECT_0;
    if (timer) {
        CloseHandle(timer);
    }
    uint64_t ms = waited ? 0 : ns / 1000000 + (ns % 1000000 != 0);
    while (ms > 0) {
        DWORD step = ms > 0x7fffffff ? 0x7fffffff : (DWORD)ms;
        Sleep(step);
        ms -= step;
    }
    return 0;
}

/* ---- randomness -------------------------------------------------------------------------------------------- */

int64_t oofsal_random(uint8_t *buf, size_t len) {
    while (len > 0) {
        ULONG n = len < 0x40000000 ? (ULONG)len : 0x40000000;
        if (BCryptGenRandom(NULL, buf, n, BCRYPT_USE_SYSTEM_PREFERRED_RNG) < 0) {
            return -(int64_t)OOFSAL_EOTHER;
        }
        buf += n;
        len -= n;
    }
    return 0;
}

/* ---- processes --------------------------------------------------------------------------------------------- */

/* The processes started and not waited for: the open handle keeps the number of the process from being given to another. */
typedef struct oofsal_process {
    struct oofsal_process *next;
    DWORD pid;
    HANDLE handle;
} oofsal_process;

static oofsal_process *oofsal_processes;
static SRWLOCK oofsal_processes_lock = SRWLOCK_INIT;

/* Appends `arg` to the command line at `out` in the quotes that programs undo (`CommandLineToArgvW`, the C library):
 * backslashes before a quote are doubled, and quotes escaped. Returns the new end. */
static wchar_t *oofsal_quote(wchar_t *out, const wchar_t *arg) {
    *out++ = L'"';
    for (;;) {
        size_t slashes = 0;
        for (; *arg == L'\\'; arg++) {
            slashes++;
        }
        size_t written = *arg == 0 ? 2 * slashes : *arg == L'"' ? 2 * slashes + 1 : slashes;
        for (; written > 0; written--) {
            *out++ = L'\\';
        }
        if (*arg == 0) {
            break;
        }
        *out++ = *arg++;
    }
    *out++ = L'"';
    return out;
}

/* The arguments of a new process: the command line, and the program as the first argument names it. */
typedef struct {
    wchar_t *line, *program;
} oofsal_command;

/* Builds the command from the `argc` arguments in `argv_buf` (each terminated by a zero byte); 0 or a negative code. */
static int64_t oofsal_command_of(oofsal_command *out, const char *argv_buf, size_t len, size_t argc) {
    /* every byte becomes at most two units (an escaped quote), and every argument gets quotes and a space */
    size_t cap = 2 * len + 3 * argc + 1;
    wchar_t *arg = malloc((len + 1) * sizeof *arg);
    out->line = malloc(cap * sizeof *out->line);
    out->program = NULL;
    int64_t failed = !arg || !out->line ? -(int64_t)OOFSAL_EOTHER : len > INT_MAX - 1 ? -(int64_t)OOFSAL_EINVALID : 0;
    const char *p = argv_buf, *end = argv_buf + len;
    wchar_t *line = out->line;
    for (size_t i = 0; i < argc && !failed; i++) {
        size_t bytes = p < end ? strlen(p) : 0;
        if (p >= end || oofsal_wide(arg, (int)len + 1, p, bytes) < 0) {
            failed = -(int64_t)OOFSAL_EINVALID;
            break;
        }
        if (i == 0) {
            out->program = _wcsdup(arg);
        } else {
            *line++ = L' ';
        }
        /* `cmd` takes a quoted word for the name of a program: an argument is quoted only if it would be split or lost otherwise */
        if (i == 0 || !*arg || wcspbrk(arg, L" \t\n\v\"")) {
            line = oofsal_quote(line, arg);
        } else {
            size_t units = wcslen(arg);
            memcpy(line, arg, units * sizeof *arg);
            line += units;
        }
        p += bytes + 1;
    }
    free(arg);
    if (failed || !out->program) {
        free(out->line);
        free(out->program);
        return failed ? failed : -(int64_t)OOFSAL_EOTHER;
    }
    *line = 0;
    return 0;
}

/* Finds the program `name`: a name without a directory in PATH only (`CreateProcessW` would try the current directory
 * first), `.exe` added if it has no extension. Batch files are refused: their arguments are read by the command
 * interpreter, whose rules the quotes above don't follow, so that an argument could run other commands. */
static int64_t oofsal_find_program(const wchar_t *name, wchar_t *path) {
    wchar_t *dirs = NULL;
    if (!wcspbrk(name, L"/\\:")) {
        DWORD n = GetEnvironmentVariableW(L"PATH", NULL, 0);
        dirs = malloc(((size_t)n + 1) * sizeof *dirs);
        if (!dirs) {
            return -(int64_t)OOFSAL_EOTHER;
        }
        dirs[0] = 0;
        GetEnvironmentVariableW(L"PATH", dirs, n);
    }
    /* without the list, the path is taken relative to the current directory */
    DWORD found = dirs ? SearchPathW(dirs, name, L".exe", OOFSAL_PATH_UNITS, path, NULL)
                       : GetFullPathNameW(name, OOFSAL_PATH_UNITS, path, NULL);
    if (dirs && found == 0 && wcslen(name) + 5 < OOFSAL_PATH_UNITS) {
        /* the function takes `tool1.2` for a name with an extension, and adds none */
        wchar_t program[OOFSAL_PATH_UNITS];
        wcscat(wcscpy(program, name), L".exe");
        found = SearchPathW(dirs, program, NULL, OOFSAL_PATH_UNITS, path, NULL);
    }
    free(dirs);
    if (found == 0 || found + 5 >= OOFSAL_PATH_UNITS) {
        return -(int64_t)OOFSAL_ENOT_FOUND;
    }
    if (GetFileAttributesW(path) == INVALID_FILE_ATTRIBUTES) {
        wcscat(path, L".exe");
    }
    const wchar_t *extension = wcsrchr(path, L'.');
    if (extension && (!_wcsicmp(extension, L".bat") || !_wcsicmp(extension, L".cmd"))) {
        return -(int64_t)OOFSAL_EUNSUPPORTED;
    }
    return 0;
}

/* Starts `path` with the command line `line` and the inheritable standard streams `streams`, the only handles it gets. */
static int64_t oofsal_start(const wchar_t *path, wchar_t *line, HANDLE streams[3], PROCESS_INFORMATION *process) {
    /* the list must name every handle once, and none that does not exist */
    HANDLE inherited[3];
    size_t count = 0;
    for (int s = 0; s < 3; s++) {
        if (streams[s]) {
            inherited[count++] = streams[s];
        }
    }
    SIZE_T size = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &size);
    LPPROC_THREAD_ATTRIBUTE_LIST list = malloc(size);
    if (!list || !InitializeProcThreadAttributeList(list, 1, 0, &size)) {
        free(list);
        return -(int64_t)OOFSAL_EOTHER;
    }
    STARTUPINFOEXW info = {.StartupInfo = {.cb = sizeof info, .dwFlags = STARTF_USESTDHANDLES, .hStdInput = streams[0],
                                           .hStdOutput = streams[1], .hStdError = streams[2]},
                           .lpAttributeList = list};
    BOOL ok = count == 0
              || UpdateProcThreadAttribute(list, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, inherited, count * sizeof(HANDLE), NULL, NULL);
    ok = ok && CreateProcessW(path, line, NULL, NULL, count > 0, EXTENDED_STARTUPINFO_PRESENT, NULL, NULL, &info.StartupInfo, process);
    int64_t result = ok ? 0 : oofsal_fail();
    DeleteProcThreadAttributeList(list);
    free(list);
    return result;
}

/* Prepares the standard streams of a child: new pipes for those in `pipes`, whose other ends go to `fds`, and copies of the
 * own streams for the rest. */
static int64_t oofsal_child_streams(uint8_t pipes, HANDLE streams[3], int32_t *fds) {
    static const DWORD standard[3] = {STD_INPUT_HANDLE, STD_OUTPUT_HANDLE, STD_ERROR_HANDLE};
    HANDLE self = GetCurrentProcess();
    for (int s = 0; s < 3; s++) {
        if (!(pipes & (1 << s))) {
            HANDLE own = GetStdHandle(standard[s]);
            if (own && own != INVALID_HANDLE_VALUE) {
                DuplicateHandle(self, own, self, &streams[s], 0, TRUE, DUPLICATE_SAME_ACCESS);
            }
            continue;
        }
        HANDLE read, write;
        if (!CreatePipe(&read, &write, NULL, 0)) {
            return oofsal_fail();
        }
        HANDLE child = s == 0 ? read : write, parent = s == 0 ? write : read;
        SetHandleInformation(child, HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT);
        streams[s] = child;
        int64_t fd = oofsal_descriptor(parent);
        if (fd < 0) {
            return fd;
        }
        fds[s] = (int32_t)fd;
    }
    return 0;
}

int64_t oofsal_spawn(const char *argv_buf, size_t len, size_t argc, uint8_t pipes, int32_t *fds) {
    fds[0] = fds[1] = fds[2] = -1;
    if (argc == 0 || len == 0 || argv_buf[len - 1] != 0) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    oofsal_command command;
    int64_t failed = oofsal_command_of(&command, argv_buf, len, argc);
    if (failed) {
        return failed;
    }
    wchar_t path[OOFSAL_PATH_UNITS];
    HANDLE streams[3] = {NULL, NULL, NULL};
    PROCESS_INFORMATION process;
    oofsal_process *entry = malloc(sizeof *entry);
    failed = entry ? oofsal_find_program(command.program, path) : -(int64_t)OOFSAL_EOTHER;
    fflush(stdout); /* the output of the program comes before that of the child */
    failed = failed ? failed : oofsal_child_streams(pipes, streams, fds);
    failed = failed ? failed : oofsal_start(path, command.line, streams, &process);
    free(command.line);
    free(command.program);
    for (int s = 0; s < 3; s++) {
        if (streams[s]) {
            CloseHandle(streams[s]);
        }
        if (failed && fds[s] >= 0) {
            _close(fds[s]);
            fds[s] = -1;
        }
    }
    if (failed) {
        free(entry);
        return failed;
    }
    CloseHandle(process.hThread);
    AcquireSRWLockExclusive(&oofsal_processes_lock);
    *entry = (oofsal_process){oofsal_processes, process.dwProcessId, process.hProcess};
    oofsal_processes = entry;
    ReleaseSRWLockExclusive(&oofsal_processes_lock);
    return (int64_t)process.dwProcessId;
}

/* Takes the process `pid` out of the list; its handle, or NULL. */
static HANDLE oofsal_take_process(DWORD pid) {
    AcquireSRWLockExclusive(&oofsal_processes_lock);
    oofsal_process **at = &oofsal_processes;
    while (*at && (*at)->pid != pid) {
        at = &(*at)->next;
    }
    oofsal_process *found = *at;
    if (found) {
        *at = found->next;
    }
    ReleaseSRWLockExclusive(&oofsal_processes_lock);
    HANDLE handle = found ? found->handle : NULL;
    free(found);
    return handle;
}

/* Waits for the process `pid` to end; it always ends with an exit code here (`*kind` 0), also when it was stopped. A code has
 * 32 bits, but the result only a byte: a larger one is given as 255, never as a number that might mean success. */
int64_t oofsal_wait(int32_t pid, uint8_t *kind, int32_t *code) {
    HANDLE process = oofsal_take_process((DWORD)pid);
    if (!process) {
        return -(int64_t)OOFSAL_ENOT_FOUND;
    }
    DWORD status = 0;
    bool ok = WaitForSingleObject(process, INFINITE) == WAIT_OBJECT_0 && GetExitCodeProcess(process, &status);
    int64_t failed = ok ? 0 : oofsal_fail();
    CloseHandle(process);
    *kind = 0;
    *code = status > 255 ? 255 : (int32_t)status;
    return failed;
}
