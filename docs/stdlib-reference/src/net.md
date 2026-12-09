# std.net

*Preview (not in a released version yet).* Networking: IP and socket addresses, TCP and UDP sockets, Unix domain
stream sockets, name resolution, and a readiness set (`PollSet`) for event loops. Built on
[`sal.net`](sal.md#salnet); like all of liboof it is proven statically and
adds no runtime check to a program.

```oof
use std.io
use std.net::{ NetErr, TcpStream }

u0 fetch() !NetErr {
    mut s := TcpStream::connect("example.org", 80)!       // resolves the name, tries each address
    s.write_all("GET / HTTP/1.0\r\nHost: example.org\r\n\r\n")!   // closes `s` if it fails
    mut [char; 4096] buf = ['\0'; 4096]
    n := s.read(&mut buf) catch { 0 }
    if n <= buf.len { io::println(buf[..n]) }
}                                                          // `s` is closed here
```

## Conventions

- **Sockets close themselves.** `TcpStream`, `TcpListener`, `UdpSocket`, `UnixStream` and `UnixListener` are affine
  (*since 0.0.16*; linear before): a socket is closed where it is destroyed (its variable goes out of scope, is
  overwritten or given up with `discard s`, the value holding it is destroyed, or an error leaves the function),
  ignoring a failure to close, like a socket object of Python. `s->close()` closes it earlier and panics if closing
  fails (rare, D218); `s->try_close()` returns `NetErr` (*since 0.0.9*); the descriptor is released also then.
  Destroying a socket adds no runtime check.
- **Errors** are the ids of `NetErr` (re-exported from `sal.net`), the same at every layer:

  | Id | Meaning |
  |---|---|
  | `Refused` | nobody listens at the address (or a datagram found no receiver) |
  | `Reset`, `Aborted` | the peer or the network dropped the connection |
  | `TimedOut` | a connect, read or write timeout expired, or no name server answered |
  | `AddrInUse` | another socket is bound to the address (or a Unix socket path exists) |
  | `AddrNotAvailable` | the address is not one of this machine |
  | `Unreachable` | no route to the host or network |
  | `NotConnected` | the socket has no peer |
  | `BrokenPipe` | writing after the peer closed; the process never receives SIGPIPE |
  | `WouldBlock` | a non-blocking socket has nothing to do now |
  | `Interrupted` | a signal ended a blocking call (`PollSet::wait` continues instead) |
  | `NotFound` | a host name does not resolve, or a Unix socket path does not exist |
  | `Denied` | not permitted (a port below 1024, a broadcast without `set_broadcast(true)`) |
  | `TooMany` | too many open descriptors |
  | `Invalid` | text that is not an address, a zero timeout, a datagram that is too large, … |
  | `Unsupported`, `Other` | an address family or option the system lacks; anything else |

- **Blocking.** Sockets block unless `set_nonblocking(true)` is called. `accept`, `connect`, reads, writes,
  `PollSet::wait` and `resolve` may wait; none of them is `@nowait`. With a read or write timeout, a call that waits
  too long fails with `TimedOut`; on a non-blocking socket, a call that would wait fails with `WouldBlock`.
- **Threads.** A socket stores no links, so it is isolated and can be moved into a `context` block:

  ```oof
  server := thread::spawn { serve(listener) }      // `listener` moves to the context's thread
  ```

## Addresses

All address types are copy types and implement `Eq`, `Hash` and `Fmt`. `parse` fails with `NetErr::Invalid`.

### `Ipv4Addr`

| Member | |
|---|---|
| `Ipv4Addr(u8 a, u8 b, u8 c, u8 d)` | the address `a.b.c.d` |
| `Ipv4Addr::from_bits(u32)`, `.to_bits()` | the 32 bits, the first octet highest (`0x7f000001` is `127.0.0.1`) |
| `localhost()`, `unspecified()`, `broadcast()` | `127.0.0.1`, `0.0.0.0`, `255.255.255.255` |
| `parse([]char)` | four decimal octets; octets with leading zeros (`01`) are rejected |
| `.octets()` | `[u8; 4]` |
| `.is_loopback()`, `.is_unspecified()`, `.is_private()`, `.is_link_local()`, `.is_multicast()`, `.is_broadcast()` | `127/8`, `0.0.0.0`, RFC 1918, `169.254/16`, `224/4`, `255.255.255.255` |
| `.to_ipv6_mapped()` | `::ffff:a.b.c.d` |

### `Ipv6Addr`

| Member | |
|---|---|
| `Ipv6Addr(u16 a, …, u16 h)` | the address with eight 16-bit groups |
| `Ipv6Addr::from_bits(u64 hi, u64 lo)`, `.hi()`, `.lo()` | the 128 bits in two halves |
| `localhost()`, `unspecified()` | `::1`, `::` |
| `parse([]char)` | every textual form: `::` for a run of zero groups, hex in any case, an IPv4 tail (`::ffff:192.0.2.1`); not a zone (`%eth0`) |
| `.segments()` | `[u16; 8]` |
| `.is_loopback()`, `.is_unspecified()`, `.is_multicast()`, `.is_unicast_link_local()`, `.is_unique_local()` | `::1`, `::`, `ff00::/8`, `fe80::/10`, `fc00::/7` |
| `.to_ipv4_mapped()` | the IPv4 address of `::ffff:a.b.c.d`, `none` otherwise |

Formatting follows RFC 5952: lower-case hex without leading zeros, the first longest run of two or more zero groups
written `::`, IPv4-mapped addresses as `::ffff:1.2.3.4`.

### `IpAddr`

`enum IpAddr(V4(Ipv4Addr addr), V6(Ipv6Addr addr))` with `parse` (IPv6 if the text contains a `:`), `.is_ipv4()`,
`.is_ipv6()`, `.is_loopback()`, `.is_unspecified()` and `.is_multicast()`.

### `SocketAddr`

An IP address and a port, plus a scope id for IPv6 (the interface index of a link-local address; 0: none).

| Member | |
|---|---|
| `SocketAddr(ip, u16 port)` | `ip` is an `IpAddr`, `Ipv4Addr` or `Ipv6Addr`; port 0 lets the system pick one when binding |
| `parse([]char)` | `1.2.3.4:80`, `[::1]:80`, `[fe80::1%3]:80`; host names are not resolved |
| `.ip()`, `.port()`, `.scope_id()` | |
| `.with_port(u16)`, `.with_scope_id(u32)` | a copy with another port or scope id (ignored for IPv4) |
| `.is_ipv4()`, `.is_ipv6()` | |

Formats as `127.0.0.1:80`, `[::1]:80`, `[fe80::1%3]:80`.

### Name resolution

`[SocketAddr] resolve([]char host, u16 port) !NetErr` returns the addresses of a host name (or a numeric address)
with the port, in the order the system prefers them, through `getaddrinfo`. It blocks while name servers are asked;
`NotFound` if the name does not resolve.

## TCP

### `TcpListener`

| Member | |
|---|---|
| `bind(SocketAddr)`, `bind(SocketAddr, u32 backlog)` | listens at the address (default backlog 128); sets `SO_REUSEADDR`, so a server can restart at once |
| `.accept()` | `(TcpStream, SocketAddr)`: the connection, always blocking, and the peer: `s, peer := l.accept()!` |
| `.local_addr()` | the address, with the port the system picked for port 0 |
| `.set_nonblocking(u1)` | `accept` fails with `WouldBlock` instead of waiting |
| `.take_error()` | the pending error (`?NetErr`), cleared |
| `->close()`, `->try_close()` | connections not accepted yet are refused |

### `TcpStream`

| Member | |
|---|---|
| `connect(SocketAddr)` | waits until connected: `Refused`, `TimedOut`, `Unreachable`, … |
| `connect([]char host, u16 port)` | resolves `host` and tries its addresses in turn; the last error if none accepts |
| `connect_timeout(SocketAddr, Duration)` | waits at most that long (`TimedOut`) |
| `connect_nonblocking(SocketAddr)` | starts connecting and returns a non-blocking stream; it becomes writable when the attempt ends, and `take_error()` tells whether it failed |
| `.read([]mut u8)`, `.read([]mut char)` | bytes read, at least 1 for a non-empty buffer; 0 once the peer closed its side |
| `.peek([]mut u8)` | like `read`, the data stays queued |
| `.write([]u8)`, `.write([]char)` | bytes written, possibly fewer than given |
| `.write_all([]u8)`, `.write_all([]char)` | writes everything (on a non-blocking stream: `WouldBlock` after an unknown part) |
| `std.io::Read`, `Write` | *since 0.0.9*: `.read_exact`, `.read_to_end`, `.read_text_to_end`, `.write_text`, `.write_line`, and generic code over streams (errors `IoErr`, see [std.io](io.md#streams-read-and-write)) |
| `.shutdown(Shutdown)` | `Read`, `Write` (the peer reads the end of the stream) or `Both` |
| `.peer_addr()`, `.local_addr()` | |
| `.set_nodelay(u1)`, `.nodelay()` | Nagle's algorithm off (`true`) |
| `.set_keepalive(u1)`, `.keepalive()` | keepalive probes on idle connections |
| `.set_read_timeout(?Duration)`, `.read_timeout()`, `.set_write_timeout(?Duration)`, `.write_timeout()` | `none`: no timeout; a zero duration is `Invalid` |
| `.set_nonblocking(u1)` | |
| `.set_ttl(u32)`, `.ttl()` | IPv4 time to live / IPv6 hop limit |
| `.take_error()` | the pending error, cleared |
| `->close()`, `->try_close()` | |

## UDP: `UdpSocket`

| Member | |
|---|---|
| `bind(SocketAddr)` | a socket bound to the address (port 0: any free port) |
| `.send_to([]u8, SocketAddr)` | one datagram; `Invalid` if too large, `Denied` for a broadcast without permission |
| `.recv_from([]mut u8)`, `.peek_from([]mut u8)` | `(usize, SocketAddr)`: the length and the sender; what does not fit in the buffer is lost |
| `.connect(SocketAddr)` | fixes the peer (sends nothing); then `.send([]u8)`, `.recv([]mut u8)`, `.peek([]mut u8)` |
| `.local_addr()`, `.peer_addr()` | |
| `.set_broadcast(u1)`, `.broadcast()` | |
| `.join_multicast(Ipv4Addr group, Ipv4Addr iface)`, `.leave_multicast(..)` | IPv4 groups on the interface with that address (`0.0.0.0`: the system's choice) |
| `.join_multicast(Ipv6Addr group, u32 iface)`, `.leave_multicast(..)` | IPv6 groups on the interface with that index (0: the system's choice) |
| `.set_multicast_loop(u1)`, `.multicast_loop()`, `.set_multicast_ttl(u32)`, `.multicast_ttl()` | |
| `.set_ttl(u32)`, `.ttl()`, timeouts, `.set_nonblocking(u1)`, `.take_error()` | as for `TcpStream` |
| `->close()`, `->try_close()` | |

## Unix domain sockets

`UnixStream` and `UnixListener` are stream sockets named by a path in the file system (at most about 100 bytes:
`Invalid` otherwise), for processes on the same machine.

| Member | |
|---|---|
| `UnixListener::bind([]char path)` | creates the socket file; `AddrInUse` if the path exists (remove a stale file with `std.fs::remove`) |
| `listener.accept()` | the connection's `UnixStream` |
| `UnixStream::connect([]char path)` | `NotFound` without a socket there, `Refused` if nobody listens |
| `.read`, `.write`, `.write_all`, `Read` and `Write`, `.shutdown`, timeouts, `.set_nonblocking` | as for `TcpStream` |
| `->close()`, `->try_close()` | closing a listener does not remove its file |

## Event loops: `PollSet`

A `PollSet` waits until one of several sockets is ready, through the portable `poll` of POSIX. It refers to sockets
by descriptor and does not own them.

```oof
mut set := net::PollSet()
li := set.add(&listener, net::Interest::Read)       // entries are numbered in order
si := set.add(&stream, net::Interest::ReadWrite)
n := set.wait(Duration::from_millis(100))!          // ready entries, 0 after the timeout
if set.readiness(li).readable { s, peer := listener.accept()! ... }
```

| Member | |
|---|---|
| `PollSet()` | an empty set |
| `.add(&S, Interest)` | for every `S: AsFd`; returns the entry's index |
| `.add_fd(i32 fd, Interest)` | any descriptor `poll` accepts, also a pipe |
| `.set_interest(usize, Interest)` | `Interest::Read`, `Write` or `ReadWrite` |
| `.remove(usize)` | stops watching the entry; the indices of the others stay |
| `.clear()`, `.len()` | |
| `.wait(?Duration)` | the number of ready entries (`none`: no limit); a wait that a signal interrupts continues with the rest of the timeout (measured on the monotonic clock; no limit stays no limit), so it never fails with `Interrupted` (*since 0.0.9*) |
| `.readiness(usize)` | `Readiness(readable, writable, hangup, error)` of the last `wait` |

`readable` means that a read or accept will not wait (it may return 0 at the end of the stream); `writable` that a
write will not wait, or that a non-blocking connect has ended; `hangup` that the peer closed; `error` that an error
is pending (see `take_error`) or the descriptor is not open.

## Raw descriptors

For libraries that wrap sockets (TLS, protocol libraries, other event loops):

| Member | |
|---|---|
| `trait AsFd { i32 .as_fd() }` | implemented by every socket type; the descriptor stays owned by the socket |
| `s->into_fd()` | gives up the socket without closing it: the caller owns the descriptor |
| `unsafe T::from_fd(i32 fd)` | takes ownership of an open socket descriptor; nothing else may use or close it, and it must not have `SO_LINGER` set |

## Platforms

The port `posix` supports Linux and macOS. Sockets are created close-on-exec; on Linux with `SOCK_CLOEXEC` and
`accept4`, on macOS with `fcntl`. A write to a closed connection never raises SIGPIPE: on Linux every send passes
`MSG_NOSIGNAL`, on macOS every socket gets `SO_NOSIGPIPE` (also one taken over with `from_fd`). Accepted sockets are
blocking on both systems (macOS would otherwise let them inherit the listener's non-blocking mode).
