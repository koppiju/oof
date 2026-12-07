/* Network helpers of the SAL port `posix` (liboof/sal/ports/posix/net.oof): sockets, name resolution and readiness for
 * Linux, macOS and the other Unix systems. Compiled only into programs that call one of them; the error codes come
 * from oofrt.c.
 *
 * The oof side never sees a `struct sockaddr`: its layout differs between the systems (BSD systems have a length
 * byte `sin_len` first). Addresses cross the boundary as a *portable address*, four `uint64_t`:
 *
 *   a[0]  the first 8 bytes of the IP address, big-endian (0 for IPv4)
 *   a[1]  the last 8 bytes of the IP address, big-endian (IPv4: the address in the low 32 bits)
 *   a[2]  bits 0-7: the family (4, 6, or 0 for none), bits 8-23: the port, bits 32-63: the IPv6 flow information
 *   a[3]  the IPv6 scope id
 *
 * The differences between the systems, each handled in one place below:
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

/* `-code` of the error `e`. */
static int64_t oofsal_net_error(int e) {
    return -(int64_t)oofrt_error_code(e);
}

/* `-code` of the current `errno`. */
static int64_t oofsal_net_fail(void) {
    return oofsal_net_error(errno);
}

/* `-code` of the current `errno` after a read or write on `fd`: a blocking socket reports an expired read or write
 * timeout as EAGAIN, which becomes TIMED_OUT (WOULD_BLOCK only for non-blocking sockets). */
static int64_t oofsal_net_fail_io(int32_t fd) {
    int e = errno;
    if (e == EAGAIN || e == EWOULDBLOCK) {
        int fl = fcntl(fd, F_GETFL);
        if (fl >= 0 && !(fl & O_NONBLOCK)) {
            return -(int64_t)OOFSAL_ETIMED_OUT;
        }
    }
    return oofsal_net_error(e);
}

/* ---- addresses --------------------------------------------------------------------------------------------- */

/* Converts the portable address `a` into `*ss`; its length in `*len`. False for an unknown family. */
static int oofsal_net_to_sockaddr(const uint64_t *a, struct sockaddr_storage *ss, socklen_t *len) {
    memset(ss, 0, sizeof *ss);
    uint8_t family = (uint8_t)(a[2] & 0xff);
    uint16_t port = (uint16_t)((a[2] >> 8) & 0xffff);
    if (family == 4) {
        struct sockaddr_in *sin = (struct sockaddr_in *)ss;
        sin->sin_family = AF_INET;
        sin->sin_port = htons(port);
        sin->sin_addr.s_addr = htonl((uint32_t)a[1]);
        *len = sizeof *sin;
#ifdef OOFSAL_NET_SA_LEN
        sin->sin_len = sizeof *sin;
#endif
        return 1;
    }
    if (family == 6) {
        struct sockaddr_in6 *sin6 = (struct sockaddr_in6 *)ss;
        sin6->sin6_family = AF_INET6;
        sin6->sin6_port = htons(port);
        sin6->sin6_flowinfo = htonl((uint32_t)(a[2] >> 32));
        sin6->sin6_scope_id = (uint32_t)a[3];
        for (int i = 0; i < 8; i++) {
            sin6->sin6_addr.s6_addr[i] = (uint8_t)(a[0] >> (56 - 8 * i));
            sin6->sin6_addr.s6_addr[8 + i] = (uint8_t)(a[1] >> (56 - 8 * i));
        }
        *len = sizeof *sin6;
#ifdef OOFSAL_NET_SA_LEN
        sin6->sin6_len = sizeof *sin6;
#endif
        return 1;
    }
    return 0;
}

/* Converts `*sa` into the portable address `a`; family 0 for other families (an unnamed Unix socket). */
static void oofsal_net_from_sockaddr(const struct sockaddr *sa, uint64_t *a) {
    a[0] = a[1] = a[2] = a[3] = 0;
    if (sa->sa_family == AF_INET) {
        const struct sockaddr_in *sin = (const struct sockaddr_in *)sa;
        a[1] = ntohl(sin->sin_addr.s_addr);
        a[2] = 4 | (uint64_t)ntohs(sin->sin_port) << 8;
    } else if (sa->sa_family == AF_INET6) {
        const struct sockaddr_in6 *sin6 = (const struct sockaddr_in6 *)sa;
        for (int i = 0; i < 8; i++) {
            a[0] = a[0] << 8 | sin6->sin6_addr.s6_addr[i];
            a[1] = a[1] << 8 | sin6->sin6_addr.s6_addr[8 + i];
        }
        a[2] = 6 | (uint64_t)ntohs(sin6->sin6_port) << 8 | (uint64_t)ntohl(sin6->sin6_flowinfo) << 32;
        a[3] = sin6->sin6_scope_id;
    }
}

/* Fills `*sun` with the path `p`/`len`; its length in `*len`. False if the path is empty, too long or contains a zero
 * byte. */
static int oofsal_net_to_unix(const char *p, size_t n, struct sockaddr_un *sun, socklen_t *len) {
    memset(sun, 0, sizeof *sun);
    if (n == 0 || n >= sizeof sun->sun_path || memchr(p, 0, n)) {
        return 0;
    }
    sun->sun_family = AF_UNIX;
    memcpy(sun->sun_path, p, n);
    *len = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + n + 1);
#ifdef OOFSAL_NET_SA_LEN
    sun->sun_len = (uint8_t)*len;
#endif
    return 1;
}

/* ---- sockets ----------------------------------------------------------------------------------------------- */

/* Sets or clears O_NONBLOCK of `fd`; false on failure. */
static int oofsal_net_set_nonblocking(int fd, int on) {
    int fl = fcntl(fd, F_GETFL);
    if (fl < 0) {
        return 0;
    }
    int want = on ? fl | O_NONBLOCK : fl & ~O_NONBLOCK;
    return want == fl || fcntl(fd, F_SETFL, want) == 0;
}

#ifndef OOFSAL_NET_ATOMIC_FLAGS
/* Prepares a socket that was created without the atomic flags: close-on-exec, the blocking mode `nonblocking`, and
 * (where sends cannot pass MSG_NOSIGNAL) no SIGPIPE. Closes `fd` and returns `-code` on failure, else `fd`. */
static int64_t oofsal_net_prepare(int fd, int nonblocking) {
    int ok = fcntl(fd, F_SETFD, FD_CLOEXEC) == 0 && oofsal_net_set_nonblocking(fd, nonblocking);
#ifdef OOFSAL_NET_NOSIGPIPE_OPTION
    int one = 1;
    ok = ok && setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one) == 0;
#endif
    if (!ok) {
        int64_t err = oofsal_net_fail();
        close(fd);
        return err;
    }
    return fd;
}
#endif

/* A new socket: `domain` 4 (IPv4), 6 (IPv6) or 1 (Unix), `kind` 1 (stream) or 2 (datagram). Returns its
 * descriptor, close-on-exec. */
int64_t oofsal_net_socket(uint8_t domain, uint8_t kind, uint8_t nonblocking) {
    int d = domain == 4 ? AF_INET : domain == 6 ? AF_INET6 : domain == 1 ? AF_UNIX : -1;
    int t = kind == 1 ? SOCK_STREAM : kind == 2 ? SOCK_DGRAM : -1;
    if (d < 0 || t < 0) {
        return -(int64_t)OOFSAL_EINVALID;
    }
#ifdef OOFSAL_NET_ATOMIC_FLAGS
    int fd = socket(d, t | SOCK_CLOEXEC | (nonblocking ? SOCK_NONBLOCK : 0), 0);
    return fd < 0 ? oofsal_net_fail() : fd;
#else
    int fd = socket(d, t, 0);
    return fd < 0 ? oofsal_net_fail() : oofsal_net_prepare(fd, nonblocking);
#endif
}

/* Takes over a descriptor made elsewhere: where sends cannot suppress SIGPIPE, the socket option does (a failure,
 * on a descriptor that is not a socket, is ignored: every socket call then fails anyway). */
int64_t oofsal_net_adopt(int32_t fd) {
#ifdef OOFSAL_NET_NOSIGPIPE_OPTION
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#else
    (void)fd;
#endif
    return 0;
}

int64_t oofsal_net_bind(int32_t fd, const uint64_t *addr) {
    struct sockaddr_storage ss;
    socklen_t len;
    if (!oofsal_net_to_sockaddr(addr, &ss, &len)) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    return bind(fd, (struct sockaddr *)&ss, len) < 0 ? oofsal_net_fail() : 0;
}

int64_t oofsal_net_bind_unix(int32_t fd, const char *path, size_t n) {
    struct sockaddr_un sun;
    socklen_t len;
    if (!oofsal_net_to_unix(path, n, &sun, &len)) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    return bind(fd, (struct sockaddr *)&sun, len) < 0 ? oofsal_net_fail() : 0;
}

int64_t oofsal_net_listen(int32_t fd, uint32_t backlog) {
    int b = backlog > (uint32_t)INT_MAX ? INT_MAX : (int)backlog;
    return listen(fd, b) < 0 ? oofsal_net_fail() : 0;
}

/* Accepts a connection; stores the peer's portable address in `peer`. The new socket is close-on-exec and blocking
 * on every system. */
int64_t oofsal_net_accept(int32_t fd, uint64_t *peer) {
    struct sockaddr_storage ss;
    socklen_t len = sizeof ss;
    memset(&ss, 0, sizeof ss);
#ifdef OOFSAL_NET_ATOMIC_FLAGS
    int c = accept4(fd, (struct sockaddr *)&ss, &len, SOCK_CLOEXEC);
    if (c < 0) {
        return oofsal_net_fail_io(fd);
    }
#else
    int c = accept(fd, (struct sockaddr *)&ss, &len);
    if (c < 0) {
        return oofsal_net_fail_io(fd);
    }
    int64_t prepared = oofsal_net_prepare(c, 0);
    if (prepared < 0) {
        return prepared;
    }
#endif
    oofsal_net_from_sockaddr((struct sockaddr *)&ss, peer);
    return c;
}

/* Nanoseconds of the monotonic clock. */
static int64_t oofsal_net_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

/* Milliseconds for `poll` from nanoseconds: -1 (forever) for a negative value, rounded up, at most INT_MAX. */
static int oofsal_net_poll_ms(int64_t ns) {
    if (ns < 0) {
        return -1;
    }
    int64_t ms = ns / 1000000 + (ns % 1000000 != 0);
    return ms > INT_MAX ? INT_MAX : (int)ms;
}

/* Waits up to `timeout_ns` for the connection attempt of the non-blocking socket `fd` to finish; 0 or `-code`. */
static int64_t oofsal_net_finish_connect(int fd, int64_t timeout_ns) {
    int64_t deadline = oofsal_net_now() + timeout_ns;
    for (;;) {
        int64_t left = deadline - oofsal_net_now();
        struct pollfd p = {fd, POLLOUT, 0};
        int r = poll(&p, 1, oofsal_net_poll_ms(left < 0 ? 0 : left));
        if (r < 0 && errno == EINTR) {
            continue;
        }
        if (r < 0) {
            return oofsal_net_fail();
        }
        if (r == 0) {
            return -(int64_t)OOFSAL_ETIMED_OUT;
        }
        int err = 0;
        socklen_t len = sizeof err;
        if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &len) < 0) {
            return oofsal_net_fail();
        }
        return err ? oofsal_net_error(err) : 0;
    }
}

/* Connects `fd` to `addr`. `timeout_ns < 0`: as the socket's mode says (blocking: waits; non-blocking: returns 1
 * while the connection is in progress). `timeout_ns >= 0`: waits at most that long (TIMED_OUT), also for a
 * blocking socket, whose mode is restored afterwards. Returns 0 once connected. */
int64_t oofsal_net_connect(int32_t fd, const uint64_t *addr, int64_t timeout_ns) {
    struct sockaddr_storage ss;
    socklen_t len;
    if (!oofsal_net_to_sockaddr(addr, &ss, &len)) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    if (timeout_ns < 0) {
        if (connect(fd, (struct sockaddr *)&ss, len) == 0) {
            return 0;
        }
        return errno == EINPROGRESS ? 1 : oofsal_net_fail();
    }
    int fl = fcntl(fd, F_GETFL);
    if (fl < 0 || (!(fl & O_NONBLOCK) && fcntl(fd, F_SETFL, fl | O_NONBLOCK) < 0)) {
        return oofsal_net_fail();
    }
    int64_t r = 0;
    if (connect(fd, (struct sockaddr *)&ss, len) < 0) {
        r = errno == EINPROGRESS ? oofsal_net_finish_connect(fd, timeout_ns) : oofsal_net_fail();
    }
    if (!(fl & O_NONBLOCK)) {
        (void)fcntl(fd, F_SETFL, fl);
    }
    return r;
}

int64_t oofsal_net_connect_unix(int32_t fd, const char *path, size_t n) {
    struct sockaddr_un sun;
    socklen_t len;
    if (!oofsal_net_to_unix(path, n, &sun, &len)) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    return connect(fd, (struct sockaddr *)&sun, len) < 0 ? oofsal_net_fail() : 0;
}

int64_t oofsal_net_recv(int32_t fd, uint8_t *buf, size_t len, uint8_t peek) {
    ssize_t n = recv(fd, buf, len, peek ? MSG_PEEK : 0);
    return n < 0 ? oofsal_net_fail_io(fd) : (int64_t)n;
}

int64_t oofsal_net_send(int32_t fd, const uint8_t *bytes, size_t len) {
    ssize_t n = send(fd, bytes, len, OOFSAL_NET_SEND_FLAGS);
    return n < 0 ? oofsal_net_fail_io(fd) : (int64_t)n;
}

/* Receives a datagram; stores the sender's portable address in `from`. */
int64_t oofsal_net_recv_from(int32_t fd, uint8_t *buf, size_t len, uint8_t peek, uint64_t *from) {
    struct sockaddr_storage ss;
    socklen_t sl = sizeof ss;
    memset(&ss, 0, sizeof ss);
    ssize_t n = recvfrom(fd, buf, len, peek ? MSG_PEEK : 0, (struct sockaddr *)&ss, &sl);
    if (n < 0) {
        return oofsal_net_fail_io(fd);
    }
    oofsal_net_from_sockaddr((struct sockaddr *)&ss, from);
    return (int64_t)n;
}

int64_t oofsal_net_send_to(int32_t fd, const uint8_t *bytes, size_t len, const uint64_t *to) {
    struct sockaddr_storage ss;
    socklen_t sl;
    if (!oofsal_net_to_sockaddr(to, &ss, &sl)) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    ssize_t n = sendto(fd, bytes, len, OOFSAL_NET_SEND_FLAGS, (struct sockaddr *)&ss, sl);
    return n < 0 ? oofsal_net_fail_io(fd) : (int64_t)n;
}

/* Closes the socket `fd`; the descriptor is released also on failure. Unlike closing a file, closing a socket never
 * waits: liboof never sets SO_LINGER (and `Socket::from_fd` requires that it is not set). */
int64_t oofsal_net_close(int32_t fd) {
    return close(fd) < 0 ? oofsal_net_fail() : 0;
}

/* `how`: 0 reading, 1 writing, 2 both. */
int64_t oofsal_net_shutdown(int32_t fd, uint8_t how) {
    int h = how == 0 ? SHUT_RD : how == 1 ? SHUT_WR : SHUT_RDWR;
    return shutdown(fd, h) < 0 ? oofsal_net_fail() : 0;
}

/* The local (`peer` 0) or the remote (`peer` 1) portable address of `fd`. */
int64_t oofsal_net_name(int32_t fd, uint8_t peer, uint64_t *addr) {
    struct sockaddr_storage ss;
    socklen_t len = sizeof ss;
    memset(&ss, 0, sizeof ss);
    int r = peer ? getpeername(fd, (struct sockaddr *)&ss, &len) : getsockname(fd, (struct sockaddr *)&ss, &len);
    if (r < 0) {
        return oofsal_net_fail();
    }
    oofsal_net_from_sockaddr((struct sockaddr *)&ss, addr);
    return 0;
}

/* ---- options ----------------------------------------------------------------------------------------------- */

/* The options of `Opt` in liboof/sal/ports/posix/net.oof. */
enum {
    OOFSAL_OPT_NODELAY = 1,
    OOFSAL_OPT_KEEPALIVE = 2,
    OOFSAL_OPT_REUSEADDR = 3,
    OOFSAL_OPT_BROADCAST = 4,
    OOFSAL_OPT_NONBLOCKING = 5,
    OOFSAL_OPT_READ_TIMEOUT = 6,
    OOFSAL_OPT_WRITE_TIMEOUT = 7,
    OOFSAL_OPT_TTL = 8,
    OOFSAL_OPT_V6ONLY = 9,
    OOFSAL_OPT_MULTICAST_LOOP = 10,
    OOFSAL_OPT_MULTICAST_TTL = 11,
    OOFSAL_OPT_RECV_BUFFER = 12,
    OOFSAL_OPT_SEND_BUFFER = 13,
};

/* Whether `fd` is an IPv6 socket (the IP options have an IPv6 variant). */
static int oofsal_net_is_v6(int fd) {
    struct sockaddr_storage ss;
    socklen_t len = sizeof ss;
    memset(&ss, 0, sizeof ss);
    return getsockname(fd, (struct sockaddr *)&ss, &len) == 0 && ss.ss_family == AF_INET6;
}

/* The level and name of the integer option `opt` for `fd`; false for an option that is not an integer option. */
static int oofsal_net_int_option(int fd, uint8_t opt, int *level, int *name) {
    switch (opt) {
    case OOFSAL_OPT_NODELAY: *level = IPPROTO_TCP; *name = TCP_NODELAY; return 1;
    case OOFSAL_OPT_KEEPALIVE: *level = SOL_SOCKET; *name = SO_KEEPALIVE; return 1;
    case OOFSAL_OPT_REUSEADDR: *level = SOL_SOCKET; *name = SO_REUSEADDR; return 1;
    case OOFSAL_OPT_BROADCAST: *level = SOL_SOCKET; *name = SO_BROADCAST; return 1;
    case OOFSAL_OPT_RECV_BUFFER: *level = SOL_SOCKET; *name = SO_RCVBUF; return 1;
    case OOFSAL_OPT_SEND_BUFFER: *level = SOL_SOCKET; *name = SO_SNDBUF; return 1;
    case OOFSAL_OPT_V6ONLY: *level = IPPROTO_IPV6; *name = IPV6_V6ONLY; return 1;
    case OOFSAL_OPT_TTL:
        if (oofsal_net_is_v6(fd)) { *level = IPPROTO_IPV6; *name = IPV6_UNICAST_HOPS; }
        else { *level = IPPROTO_IP; *name = IP_TTL; }
        return 1;
    case OOFSAL_OPT_MULTICAST_LOOP:
        if (oofsal_net_is_v6(fd)) { *level = IPPROTO_IPV6; *name = IPV6_MULTICAST_LOOP; }
        else { *level = IPPROTO_IP; *name = IP_MULTICAST_LOOP; }
        return 1;
    case OOFSAL_OPT_MULTICAST_TTL:
        if (oofsal_net_is_v6(fd)) { *level = IPPROTO_IPV6; *name = IPV6_MULTICAST_HOPS; }
        else { *level = IPPROTO_IP; *name = IP_MULTICAST_TTL; }
        return 1;
    default: return 0;
    }
}

/* SO_RCVTIMEO (`opt` READ_TIMEOUT) or SO_SNDTIMEO. */
static int oofsal_net_timeout_name(uint8_t opt) {
    return opt == OOFSAL_OPT_READ_TIMEOUT ? SO_RCVTIMEO : SO_SNDTIMEO;
}

/* Sets the option `opt` of `fd` to `value`: 0 or 1 for the switches, nanoseconds for the timeouts (0: none), a
 * count otherwise. */
int64_t oofsal_net_set_option(int32_t fd, uint8_t opt, int64_t value) {
    if (value < 0) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    if (opt == OOFSAL_OPT_NONBLOCKING) {
        return oofsal_net_set_nonblocking(fd, value != 0) ? 0 : oofsal_net_fail();
    }
    if (opt == OOFSAL_OPT_READ_TIMEOUT || opt == OOFSAL_OPT_WRITE_TIMEOUT) {
        /* a positive timeout below the resolution of `timeval` must not become 0, which means "no timeout" */
        int64_t us = value / 1000 + (value > 0 && value < 1000);
        struct timeval tv = {(time_t)(us / 1000000), (suseconds_t)(us % 1000000)};
        return setsockopt(fd, SOL_SOCKET, oofsal_net_timeout_name(opt), &tv, sizeof tv) < 0 ? oofsal_net_fail() : 0;
    }
    int level, name;
    if (!oofsal_net_int_option(fd, opt, &level, &name) || value > INT_MAX) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    int v = (int)value;
    /* IP_MULTICAST_LOOP and IP_MULTICAST_TTL take an unsigned char on some systems; every system accepts an int */
    return setsockopt(fd, level, name, &v, sizeof v) < 0 ? oofsal_net_fail() : 0;
}

/* The value of the option `opt` of `fd`, in the units of `oofsal_net_set_option`. */
int64_t oofsal_net_option(int32_t fd, uint8_t opt) {
    if (opt == OOFSAL_OPT_NONBLOCKING) {
        int fl = fcntl(fd, F_GETFL);
        return fl < 0 ? oofsal_net_fail() : (fl & O_NONBLOCK) != 0;
    }
    if (opt == OOFSAL_OPT_READ_TIMEOUT || opt == OOFSAL_OPT_WRITE_TIMEOUT) {
        struct timeval tv = {0, 0};
        socklen_t len = sizeof tv;
        if (getsockopt(fd, SOL_SOCKET, oofsal_net_timeout_name(opt), &tv, &len) < 0) {
            return oofsal_net_fail();
        }
        return (int64_t)tv.tv_sec * 1000000000 + (int64_t)tv.tv_usec * 1000;
    }
    int level, name;
    if (!oofsal_net_int_option(fd, opt, &level, &name)) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    /* a one-byte result (IP_MULTICAST_LOOP on some systems) fills only the first byte of the zeroed int */
    int v = 0;
    socklen_t len = sizeof v;
    if (getsockopt(fd, level, name, &v, &len) < 0) {
        return oofsal_net_fail();
    }
    if (len == 1) {
        v = *(unsigned char *)&v;
    }
    return v < 0 ? 0 : v;
}

/* The pending error of `fd` (SO_ERROR, which it clears): its positive code, 0 for none. */
int64_t oofsal_net_take_error(int32_t fd) {
    int err = 0;
    socklen_t len = sizeof err;
    if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &len) < 0) {
        return oofsal_net_fail();
    }
    return err ? (int64_t)oofrt_error_code(err) : 0;
}

/* Joins (`join` 1) or leaves a multicast group: IPv4 with the local interface address `iface`, IPv6 with the
 * interface index in the scope id of `iface` (0: the system's choice). */
int64_t oofsal_net_membership(int32_t fd, uint8_t join, const uint64_t *group, const uint64_t *iface) {
    uint8_t family = (uint8_t)(group[2] & 0xff);
    int r;
    if (family == 4) {
        struct ip_mreq m;
        memset(&m, 0, sizeof m);
        m.imr_multiaddr.s_addr = htonl((uint32_t)group[1]);
        m.imr_interface.s_addr = htonl((uint32_t)iface[1]);
        r = setsockopt(fd, IPPROTO_IP, join ? IP_ADD_MEMBERSHIP : IP_DROP_MEMBERSHIP, &m, sizeof m);
    } else if (family == 6) {
        struct ipv6_mreq m;
        memset(&m, 0, sizeof m);
        for (int i = 0; i < 8; i++) {
            m.ipv6mr_multiaddr.s6_addr[i] = (uint8_t)(group[0] >> (56 - 8 * i));
            m.ipv6mr_multiaddr.s6_addr[8 + i] = (uint8_t)(group[1] >> (56 - 8 * i));
        }
        m.ipv6mr_interface = (unsigned)iface[3];
        r = setsockopt(fd, IPPROTO_IPV6, join ? IPV6_JOIN_GROUP : IPV6_LEAVE_GROUP, &m, sizeof m);
    } else {
        return -(int64_t)OOFSAL_EINVALID;
    }
    return r < 0 ? oofsal_net_fail() : 0;
}

/* ---- readiness --------------------------------------------------------------------------------------------- */

/* The interest and readiness bits of liboof/sal/ports/posix/net.oof. */
enum { OOFSAL_READABLE = 1, OOFSAL_WRITABLE = 2, OOFSAL_HANGUP = 4, OOFSAL_ERROR = 8 };

/* Pollfds on the stack; more are allocated. */
#define OOFSAL_POLL_STACK 64

/* Waits until one of the `n` descriptors `fds` is ready for what `interest` asks (bits READABLE and WRITABLE), at
 * most `timeout_ns` (negative: forever). Stores the readiness bits of each in `ready` and returns the number of
 * descriptors that are ready (0 after the timeout). A negative descriptor is ignored. */
int64_t oofsal_net_poll(const int32_t *fds, const uint8_t *interest, uint8_t *ready, size_t n, int64_t timeout_ns) {
    struct pollfd local[OOFSAL_POLL_STACK];
    struct pollfd *p = local;
    if (n > OOFSAL_POLL_STACK) {
        p = n > SIZE_MAX / sizeof *p ? NULL : malloc(n * sizeof *p);
        if (!p) {
            return -(int64_t)OOFSAL_EOTHER;
        }
    }
    for (size_t i = 0; i < n; i++) {
        p[i].fd = fds[i];
        int in = (interest[i] & OOFSAL_READABLE) ? POLLIN : 0, out = (interest[i] & OOFSAL_WRITABLE) ? POLLOUT : 0;
        p[i].events = (short)(in | out);
        p[i].revents = 0;
    }
    int r = poll(p, (nfds_t)n, oofsal_net_poll_ms(timeout_ns));
    int64_t result = r < 0 ? oofsal_net_fail() : r;
    for (size_t i = 0; i < n; i++) {
        short e = r < 0 ? 0 : p[i].revents;
        ready[i] = (uint8_t)(((e & POLLIN) ? OOFSAL_READABLE : 0) | ((e & POLLOUT) ? OOFSAL_WRITABLE : 0) |
                             ((e & POLLHUP) ? OOFSAL_HANGUP : 0) | ((e & (POLLERR | POLLNVAL)) ? OOFSAL_ERROR : 0));
    }
    if (p != local) {
        free(p);
    }
    return result;
}

/* ---- name resolution --------------------------------------------------------------------------------------- */

/* The code of the `getaddrinfo` error `e`. */
static int64_t oofsal_net_gai_error(int e) {
    switch (e) {
    case EAI_NONAME:
#if defined(EAI_NODATA) && EAI_NODATA != EAI_NONAME
    case EAI_NODATA:
#endif
    case EAI_FAMILY: return -(int64_t)OOFSAL_ENOT_FOUND;
    case EAI_AGAIN: return -(int64_t)OOFSAL_ETIMED_OUT;
    case EAI_BADFLAGS:
    case EAI_SERVICE:
    case EAI_SOCKTYPE: return -(int64_t)OOFSAL_EINVALID;
    case EAI_SYSTEM: return oofsal_net_fail();
    default: return -(int64_t)OOFSAL_EOTHER;
    }
}

/* Resolves the host name or address `host`/`len` (blocking: it may ask name servers) for sockets of `kind` (1
 * stream, 2 datagram); stores the result list in `*list`, read with `oofsal_net_resolve_next` and released with
 * `oofsal_net_resolve_free`. */
int64_t oofsal_net_resolve(const char *host, size_t len, uint8_t kind, void **list) {
    char buf[NI_MAXHOST];
    if (len == 0 || len >= sizeof buf || memchr(host, 0, len)) {
        return -(int64_t)OOFSAL_EINVALID;
    }
    memcpy(buf, host, len);
    buf[len] = 0;
    struct addrinfo hints;
    memset(&hints, 0, sizeof hints);
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = kind == 2 ? SOCK_DGRAM : SOCK_STREAM;
    struct addrinfo *res = NULL;
    int e = getaddrinfo(buf, NULL, &hints, &res);
    if (e != 0) {
        return oofsal_net_gai_error(e);
    }
    *list = res;
    return 0;
}

/* The next IPv4 or IPv6 address at `*cursor` (an entry of a resolved list) as a portable address with the port
 * `port`; advances the cursor. Returns 1, or 0 at the end of the list. */
int64_t oofsal_net_resolve_next(void **cursor, uint16_t port, uint64_t *addr) {
    while (*cursor) {
        struct addrinfo *ai = *cursor;
        *cursor = ai->ai_next;
        if (ai->ai_addr && (ai->ai_family == AF_INET || ai->ai_family == AF_INET6)) {
            oofsal_net_from_sockaddr(ai->ai_addr, addr);
            addr[2] = (addr[2] & ~(uint64_t)0xffff00) | (uint64_t)port << 8;
            return 1;
        }
    }
    return 0;
}

int64_t oofsal_net_resolve_free(void *list) {
    if (list) {
        freeaddrinfo(list);
    }
    return 0;
}
