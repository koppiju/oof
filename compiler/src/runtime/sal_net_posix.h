/* The part of the network helpers (sal_net.c) for Linux, macOS and the other Unix systems. Their differences, each handled in
 * one place below or in sal_net.c:
 *
 * - close-on-exec and non-blocking sockets: `SOCK_CLOEXEC`/`SOCK_NONBLOCK` and `accept4` where the system has them
 *   (Linux), `fcntl` after `socket`/`accept` elsewhere (macOS); accepted sockets are always blocking (BSD systems
 *   let them inherit `O_NONBLOCK` from the listener, Linux does not);
 * - SIGPIPE: a write to a socket whose peer has closed must fail with `BROKEN_PIPE`, never kill the process:
 *   `MSG_NOSIGNAL` on every send where the system has it (Linux), the socket option `SO_NOSIGPIPE` set on every
 *   socket otherwise (macOS);
 * - `sin_len`/`sin6_len` in socket addresses on BSD systems;
 * - error codes: `errno` values are mapped by name in `oofrt_error_code` (oofrt.c), `getaddrinfo`'s `EAI_*` codes
 *   here (`EAI_NODATA` exists only on some systems).
 *
 * Defining OOFSAL_NET_PORTABLE selects the paths without `SOCK_CLOEXEC` and `accept4` also on Linux, so that the
 * code macOS runs can be compiled and tested there. */

#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _GNU_SOURCE 1 /* accept4 */
#endif

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

#include "oofrt.h"

#if defined(SOCK_CLOEXEC) && defined(SOCK_NONBLOCK) && defined(__linux__) && !defined(OOFSAL_NET_PORTABLE)
#define OOFSAL_NET_ATOMIC_FLAGS 1 /* socket(.., SOCK_CLOEXEC | SOCK_NONBLOCK) and accept4 */
#endif

/* macOS suppresses SIGPIPE with the socket option SO_NOSIGPIPE, its documented way (MSG_NOSIGNAL is not its API) */
#if defined(MSG_NOSIGNAL) && !defined(__APPLE__)
#define OOFSAL_NET_SEND_FLAGS MSG_NOSIGNAL
#else
#define OOFSAL_NET_SEND_FLAGS 0
#define OOFSAL_NET_NOSIGPIPE_OPTION 1 /* SO_NOSIGPIPE on every socket */
#if !defined(SO_NOSIGPIPE)
#error "the port needs MSG_NOSIGNAL or SO_NOSIGPIPE to keep a closed peer from raising SIGPIPE"
#endif
#endif

#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__NetBSD__) || defined(__OpenBSD__) || defined(__DragonFly__)
#define OOFSAL_NET_SA_LEN 1 /* socket addresses start with their length (`sin_len`, `sin6_len`) */
#endif

/* the length of one transfer */
#define OOFSAL_NET_LENGTH(len) (len)

/* the last error of a socket function, as the name in <errno.h> */
static int oofsal_net_errno(void) { return errno; }
/* the error `e` of SO_ERROR, as the name in <errno.h> */
static int oofsal_net_errno_of(int e) { return e; }

/* Sets or clears O_NONBLOCK of `fd`; false on failure. */
static int oofsal_net_set_nonblocking(int fd, int on) {
    int fl = fcntl(fd, F_GETFL);
    if (fl < 0) {
        return 0;
    }
    int want = on ? fl | O_NONBLOCK : fl & ~O_NONBLOCK;
    return want == fl || fcntl(fd, F_SETFL, want) == 0;
}

/* Whether `fd` is non-blocking; -1 on failure. */
static int oofsal_net_nonblocking(int fd) {
    int fl = fcntl(fd, F_GETFL);
    return fl < 0 ? -1 : (fl & O_NONBLOCK) != 0;
}

/* Keeps sends on `fd` from raising SIGPIPE where a flag of the send cannot; false on failure. */
static int oofsal_net_quiet(int fd) {
#ifdef OOFSAL_NET_NOSIGPIPE_OPTION
    int one = 1;
    return setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one) == 0;
#else
    (void)fd;
    return 1;
#endif
}

#ifndef OOFSAL_NET_ATOMIC_FLAGS
/* Prepares the socket `fd` (or an error, < 0) that was created without the atomic flags: close-on-exec, the blocking mode
 * `nonblocking` and no SIGPIPE. Closes it and returns -1 on failure, else `fd`. */
static int oofsal_net_prepare(int fd, int nonblocking) {
    if (fd >= 0 && !(fcntl(fd, F_SETFD, FD_CLOEXEC) == 0 && oofsal_net_set_nonblocking(fd, nonblocking) && oofsal_net_quiet(fd))) {
        int e = errno;
        close(fd);
        errno = e;
        return -1;
    }
    return fd;
}
#endif

/* A new socket, close-on-exec; -1 on failure. */
static int oofsal_net_open(int domain, int type, int nonblocking) {
#ifdef OOFSAL_NET_ATOMIC_FLAGS
    return socket(domain, type | SOCK_CLOEXEC | (nonblocking ? SOCK_NONBLOCK : 0), 0);
#else
    return oofsal_net_prepare(socket(domain, type, 0), nonblocking);
#endif
}

/* The next connection of the listener `fd` as a blocking socket, close-on-exec; -1 on failure. */
static int oofsal_net_accept_blocking(int fd, struct sockaddr *peer, socklen_t *len) {
#ifdef OOFSAL_NET_ATOMIC_FLAGS
    return accept4(fd, peer, len, SOCK_CLOEXEC);
#else
    return oofsal_net_prepare(accept(fd, peer, len), 0);
#endif
}

/* `connect`; EINPROGRESS while the attempt of a non-blocking socket goes on. */
static int oofsal_net_start_connect(int fd, const struct sockaddr *to, socklen_t len) { return connect(fd, to, len); }

/* `recvfrom`: of a datagram longer than `len`, the first `len` bytes. */
static ssize_t oofsal_net_receive(int fd, uint8_t *buf, size_t len, int flags, struct sockaddr *from, socklen_t *from_len) {
    return recvfrom(fd, buf, len, flags, from, from_len);
}

/* Sets the timeout `name` (SO_RCVTIMEO or SO_SNDTIMEO) to `ns` nanoseconds, 0 for none; false on failure. */
static int oofsal_net_set_timeout(int fd, int name, int64_t ns) {
    /* a positive timeout below the resolution of `timeval` must not become 0, which means "no timeout" */
    int64_t us = ns / 1000 + (ns > 0 && ns < 1000);
    struct timeval tv = {(time_t)(us / 1000000), (suseconds_t)(us % 1000000)};
    return setsockopt(fd, SOL_SOCKET, name, &tv, sizeof tv) == 0;
}

/* The timeout `name` of `fd` in nanoseconds; -1 on failure. */
static int64_t oofsal_net_timeout(int fd, int name) {
    struct timeval tv = {0, 0};
    socklen_t len = sizeof tv;
    if (getsockopt(fd, SOL_SOCKET, name, &tv, &len) < 0) {
        return -1;
    }
    return (int64_t)tv.tv_sec * 1000000000 + (int64_t)tv.tv_usec * 1000;
}

static int oofsal_net_close_socket(int fd) { return close(fd); }

/* `poll` on the `n` descriptors `fds`. */
static int oofsal_net_wait(struct pollfd *fds, size_t n, int ms) { return poll(fds, (nfds_t)n, ms); }

/* Nanoseconds of the monotonic clock. */
static int64_t oofsal_net_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
