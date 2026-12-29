/* The part of the network helpers (sal_net.c) for Windows 10 and later (Winsock 2). A socket is a handle, not a descriptor of
 * the C library; its value fits into 32 bits, as all handles of the system do.
 *
 * What differs from the Unix systems:
 *
 * - the library must be started before its first use, and has error codes of its own;
 * - the system does not tell whether a socket is non-blocking: the sockets in that mode are listed here;
 * - a datagram longer than the buffer is an error, and an answer "port unreachable" to a datagram sent earlier breaks the
 *   next receive;
 * - `SO_REUSEADDR` lets another program take over a port in use. What it is for elsewhere, binding a port again right after its
 *   connections were closed, works without it: for stream sockets, setting it does nothing. */

#define _WIN32_WINNT 0x0A00 /* Windows 10: the functions that the headers declare */
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <winsock2.h>
#include <ws2tcpip.h>
#include <afunix.h>
#include <mstcpip.h>
#include <windows.h>

#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "oofrt.h"

#ifndef SIO_UDP_CONNRESET
#define SIO_UDP_CONNRESET _WSAIOW(IOC_VENDOR, 12)
#endif

#define OOFSAL_NET_SEND_FLAGS 0
/* the length of one transfer */
#define OOFSAL_NET_LENGTH(len) ((len) > INT_MAX ? INT_MAX : (int)(len))
#define SHUT_RD SD_RECEIVE
#define SHUT_WR SD_SEND
#define SHUT_RDWR SD_BOTH

__attribute__((constructor)) static void oofsal_net_start(void) {
    WSADATA data;
    /* on failure, every socket function reports it */
    (void)WSAStartup(MAKEWORD(2, 2), &data);
}

/* the error `e` of Winsock, as the name in <errno.h> */
static int oofsal_net_errno_of(int e) {
    switch (e) {
    case 0: return 0;
    case WSAEINTR: return EINTR;
    case WSAEBADF:
    case WSAEINVAL: return EINVAL;
    case WSAEACCES: return EACCES;
    case WSAEFAULT: return EFAULT;
    case WSAEMFILE:
    case WSAENOBUFS: return EMFILE;
    case WSAEWOULDBLOCK: return EWOULDBLOCK;
    case WSAEINPROGRESS: return EINPROGRESS;
    case WSAEALREADY: return EALREADY;
    case WSAENOTSOCK: return ENOTSOCK;
    case WSAEDESTADDRREQ: return EDESTADDRREQ;
    case WSAEMSGSIZE: return EMSGSIZE;
    case WSAENOPROTOOPT:
    case WSAEOPNOTSUPP: return EOPNOTSUPP;
    case WSAEPROTOTYPE:
    case WSAEPROTONOSUPPORT:
    case WSAESOCKTNOSUPPORT: return EPROTONOSUPPORT;
    case WSAEAFNOSUPPORT: return EAFNOSUPPORT;
    case WSAEADDRINUSE: return EADDRINUSE;
    case WSAEADDRNOTAVAIL: return EADDRNOTAVAIL;
    case WSAENETDOWN: return ENETDOWN;
    case WSAENETUNREACH: return ENETUNREACH;
    case WSAENETRESET:
    case WSAECONNRESET: return ECONNRESET;
    case WSAECONNABORTED: return ECONNABORTED;
    case WSAEISCONN: return EISCONN;
    case WSAENOTCONN: return ENOTCONN;
    /* writing after `shutdown` */
    case WSAESHUTDOWN: return EPIPE;
    case WSAETIMEDOUT: return ETIMEDOUT;
    case WSAECONNREFUSED: return ECONNREFUSED;
    case WSAEHOSTDOWN:
    case WSAEHOSTUNREACH: return EHOSTUNREACH;
    case ERROR_FILE_NOT_FOUND: return ENOENT; /* the path of a Unix socket */
    default: return EIO;
    }
}

/* the last error of a socket function, as the name in <errno.h> */
static int oofsal_net_errno(void) { return oofsal_net_errno_of(WSAGetLastError()); }

/* ---- the non-blocking sockets ------------------------------------------------------------------------------ */

typedef struct oofsal_net_entry {
    struct oofsal_net_entry *next;
    int fd;
} oofsal_net_entry;

static oofsal_net_entry *oofsal_net_entries;
static SRWLOCK oofsal_net_entries_lock = SRWLOCK_INIT;

/* The place of `fd` in the list, or its end; the lock is held. */
static oofsal_net_entry **oofsal_net_find(int fd) {
    oofsal_net_entry **at = &oofsal_net_entries;
    while (*at && (*at)->fd != fd) {
        at = &(*at)->next;
    }
    return at;
}

/* Takes `fd` out of the list. */
static void oofsal_net_forget(int fd) {
    AcquireSRWLockExclusive(&oofsal_net_entries_lock);
    oofsal_net_entry **at = oofsal_net_find(fd), *found = *at;
    if (found) {
        *at = found->next;
    }
    ReleaseSRWLockExclusive(&oofsal_net_entries_lock);
    free(found);
}

/* Whether `fd` is non-blocking. */
static int oofsal_net_nonblocking(int fd) {
    AcquireSRWLockShared(&oofsal_net_entries_lock);
    int found = *oofsal_net_find(fd) != NULL;
    ReleaseSRWLockShared(&oofsal_net_entries_lock);
    return found;
}

/* Makes `fd` non-blocking or blocking; false on failure. */
static int oofsal_net_set_nonblocking(int fd, int on) {
    u_long mode = on != 0;
    if (ioctlsocket((SOCKET)fd, FIONBIO, &mode) != 0) {
        return 0;
    }
    oofsal_net_forget(fd);
    if (on) {
        oofsal_net_entry *entry = malloc(sizeof *entry);
        if (!entry) {
            mode = 0;
            ioctlsocket((SOCKET)fd, FIONBIO, &mode);
            WSASetLastError(WSAENOBUFS);
            return 0;
        }
        AcquireSRWLockExclusive(&oofsal_net_entries_lock);
        *entry = (oofsal_net_entry){oofsal_net_entries, fd};
        oofsal_net_entries = entry;
        ReleaseSRWLockExclusive(&oofsal_net_entries_lock);
    }
    return 1;
}

/* ---- sockets ----------------------------------------------------------------------------------------------- */

static int oofsal_net_close_socket(int fd) {
    /* before the system gives the handle to a new socket */
    oofsal_net_forget(fd);
    return closesocket((SOCKET)fd);
}

/* Sends never raise a signal here. */
static int oofsal_net_quiet(int fd) {
    (void)fd;
    return 1;
}

/* A new socket that child processes don't inherit; -1 on failure. */
static int oofsal_net_open(int domain, int type, int nonblocking) {
    SOCKET s = WSASocketW(domain, type, 0, NULL, 0, WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT);
    if (s == INVALID_SOCKET) {
        return -1;
    }
    if (type == SOCK_DGRAM) {
        BOOL report = FALSE;
        DWORD n;
        (void)WSAIoctl(s, SIO_UDP_CONNRESET, &report, sizeof report, NULL, 0, &n, NULL, NULL);
    }
    if (nonblocking && !oofsal_net_set_nonblocking((int)s, 1)) {
        int e = WSAGetLastError();
        closesocket(s);
        WSASetLastError(e);
        return -1;
    }
    return (int)s;
}

/* The next connection of the listener `fd` as a blocking socket (it would inherit the mode of the listener) that child
 * processes don't inherit; -1 on failure. */
static int oofsal_net_accept_blocking(int fd, struct sockaddr *peer, socklen_t *len) {
    SOCKET s = accept((SOCKET)fd, peer, len);
    if (s == INVALID_SOCKET) {
        return -1;
    }
    SetHandleInformation((HANDLE)s, HANDLE_FLAG_INHERIT, 0);
    u_long mode = 0;
    ioctlsocket(s, FIONBIO, &mode);
    return (int)s;
}

/* `connect`; WSAEINPROGRESS while the attempt of a non-blocking socket goes on. */
static int oofsal_net_start_connect(int fd, const struct sockaddr *to, socklen_t len) {
    int r = connect((SOCKET)fd, to, len);
    if (r != 0 && WSAGetLastError() == WSAEWOULDBLOCK) {
        WSASetLastError(WSAEINPROGRESS);
    }
    return r;
}

/* `recvfrom`: of a datagram longer than `len`, the first `len` bytes; the end of a stream after the socket was shut down for
 * reading. */
static ssize_t oofsal_net_receive(int fd, uint8_t *buf, size_t len, int flags, struct sockaddr *from, socklen_t *from_len) {
    int n = recvfrom((SOCKET)fd, (char *)buf, OOFSAL_NET_LENGTH(len), flags, from, from_len);
    if (n >= 0) {
        return n;
    }
    switch (WSAGetLastError()) {
    case WSAEMSGSIZE: return (ssize_t)OOFSAL_NET_LENGTH(len);
    case WSAESHUTDOWN: return 0;
    default: return -1;
    }
}

/* Sets the timeout `name` (SO_RCVTIMEO or SO_SNDTIMEO) to `ns` nanoseconds, rounded up to milliseconds, 0 for none; false on
 * failure. */
static int oofsal_net_set_timeout(int fd, int name, int64_t ns) {
    int64_t rounded = ns / 1000000 + (ns % 1000000 != 0);
    DWORD ms = rounded > INT_MAX ? INT_MAX : (DWORD)rounded;
    return setsockopt((SOCKET)fd, SOL_SOCKET, name, (const char *)&ms, sizeof ms) == 0;
}

/* The timeout `name` of `fd` in nanoseconds; -1 on failure. */
static int64_t oofsal_net_timeout(int fd, int name) {
    DWORD ms = 0;
    int len = sizeof ms;
    return getsockopt((SOCKET)fd, SOL_SOCKET, name, (char *)&ms, &len) != 0 ? -1 : (int64_t)ms * 1000000;
}

/* `WSAPoll` on the `n` sockets `fds`, which refuses an empty list and one of ignored entries only: then only the time
 * passes. */
static int oofsal_net_wait(struct pollfd *fds, size_t n, int ms) {
    size_t used = 0;
    for (size_t i = 0; i < n; i++) {
        /* a negative descriptor is ignored; a failed connection attempt is reported only to who asks for writing */
        used += (int)fds[i].fd >= 0;
    }
    if (used == 0) {
        Sleep(ms < 0 ? INFINITE : (DWORD)ms);
        return 0;
    }
    if (n > ULONG_MAX) {
        WSASetLastError(WSAEINVAL);
        return -1;
    }
    return WSAPoll(fds, (ULONG)n, ms);
}

/* Whether `fd` is a stream socket. */
static int oofsal_net_is_stream(int fd) {
    int type = 0, len = sizeof type;
    return getsockopt((SOCKET)fd, SOL_SOCKET, SO_TYPE, (char *)&type, &len) == 0 && type == SOCK_STREAM;
}

/* Nanoseconds of the monotonic clock. */
static int64_t oofsal_net_now(void) {
    LARGE_INTEGER ticks, rate;
    QueryPerformanceCounter(&ticks);
    QueryPerformanceFrequency(&rate);
    return ticks.QuadPart / rate.QuadPart * 1000000000 + ticks.QuadPart % rate.QuadPart * 1000000000 / rate.QuadPart;
}
