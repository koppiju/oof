# std.net

Talking to other computers and programs over the network: TCP connections, UDP packets, Unix domain sockets, and looking
up host names.

```oof
use std.io
use std.net::{ Ipv4Addr, NetErr, SocketAddr, TcpListener, TcpStream }

// a server and a client in one program
u0 run() !NetErr {
    mut server := TcpListener::bind(SocketAddr(Ipv4Addr::localhost(), 0))!
    mut client := TcpStream::connect(server.local_addr()!)!
    connection, _ := server.accept()!
    mut c := connection

    client.write_all("hello")!
    mut [char; 100] buf = ['\0'; 100]
    n := c.read(&mut buf)!
    io::println(buf[..n])
}

u8 main() {
    run() catch e {
        io::eprintln(f"network error: {e}")
        return 1
    }
    0
}
```

```text
hello
```

A *socket* is one end of a connection. The most important types are:

- [`TcpStream`](#TcpStream), a connection over which both sides send bytes, and [`TcpListener`](#TcpListener), which
  waits for connections,
- [`UdpSocket`](#UdpSocket), which sends and receives single packets without a connection,
- [`UnixStream`](#UnixStream) and [`UnixListener`](#UnixListener), connections between programs on the same computer,
- [`SocketAddr`](#SocketAddr), an IP address with a port.

## How sockets behave

**Closing.** A socket is closed when its variable goes out of scope, also when a function is left because of an error.
`s->close()` closes it earlier.

**Waiting.** Reading, writing, `accept` and `connect` wait until they can continue. A *timeout* limits the time: the call
then fails with `TimedOut`. After `set_nonblocking(true)`, calls never wait but fail with `WouldBlock`; use this together
with [`PollSet`](#PollSet).

**Threads.** A socket can be moved to another thread: `thread::spawn { serve(connection) }`.

**Streams.** `TcpStream` and `UnixStream` implement [`Read` and `Write`](io.md#reading-and-writing-any-stream) of
`std.io`, which adds methods such as `read_to_end` and `write_line`.

## TCP connections

### `TcpStream` {#TcpStream}

```oof,item
pub struct TcpStream
```

A TCP connection. What one side writes, the other side reads in the same order. Writes and reads don't correspond to each
other: one `write` may arrive in several parts.

### `TcpStream::connect` {#tcpstream-connect}

```oof,item
pub TcpStream connect(SocketAddr addr) !NetErr
pub TcpStream connect([]char host, u16 port) !NetErr
```

Connects to an address, or to a host by its name: `TcpStream::connect("example.org", 80)`. A name can have several
addresses; they are tried one after another. The error is `Refused` if nothing listens at the address, `TimedOut` or
`Unreachable` if the computer does not answer, and `NotFound` if the name is unknown.

### `TcpStream::connect_timeout` {#tcpstream-connect_timeout}

```oof,item
pub TcpStream connect_timeout(SocketAddr addr, Duration timeout) !NetErr
```

Like `connect`, but fails with `TimedOut` if the connection is not made within `timeout`. A timeout of 0 is `Invalid`.

### `TcpStream::connect_nonblocking` {#tcpstream-connect_nonblocking}

```oof,item
pub TcpStream connect_nonblocking(SocketAddr addr) !NetErr
```

Starts to connect and returns at once with a non-blocking stream. The stream becomes writable when the attempt has ended
(see [`PollSet`](#PollSet)); `take_error` then tells whether it failed.

### `read` {#tcpstream-read}

```oof,item
pub usize mut.read([]mut u8 buf) !NetErr
pub usize mut.read([]mut char buf) !NetErr
```

Waits for data, reads at most `buf.len` bytes and returns how many. The result 0 means that the other side has closed the
connection and everything was read.

### `peek` {#tcpstream-peek}

```oof,item
pub usize mut.peek([]mut u8 buf) !NetErr
```

Like `read`, but the data is not used up: the next `read` returns it again.

### `write` {#tcpstream-write}

```oof,item
pub usize mut.write([]u8 bytes) !NetErr
pub usize mut.write([]char text) !NetErr
```

Writes from the start of the argument and returns the number of bytes written, which can be smaller than its length. If
the other side is gone, the error is `BrokenPipe` or `Reset`.

### `write_all` {#tcpstream-write_all}

```oof,item
pub u0 mut.write_all([]u8 bytes) !NetErr
pub u0 mut.write_all([]char text) !NetErr
```

Writes everything. If it fails, a part may have been written. On a non-blocking stream use `write` instead, because
`write_all` fails with `WouldBlock` when the system cannot take more.

### `shutdown` {#tcpstream-shutdown}

```oof,item
pub u0 mut.shutdown(Shutdown how) !NetErr
```

Ends one direction of the connection, or both. After `shutdown(Shutdown::Write)`, the other side reads the end of the
stream, while this side can still read the answer.

### `Shutdown` {#Shutdown}

```oof,item
@copy
pub enum Shutdown(Read, Write, Both)
```

What `shutdown` ends: reading, writing or both. The type is declared in [`sal.net`](sal.md#salnet).

### `peer_addr`, `local_addr` {#tcpstream-peer_addr}

```oof,item
pub SocketAddr .peer_addr() !NetErr
pub SocketAddr .local_addr() !NetErr
```

The address of the other side and of this side.

### `set_read_timeout`, `set_write_timeout`, … {#tcpstream-timeouts}

```oof,item
pub u0 mut.set_read_timeout(?Duration t) !NetErr
pub ?Duration .read_timeout() !NetErr
pub u0 mut.set_write_timeout(?Duration t) !NetErr
pub ?Duration .write_timeout() !NetErr
```

How long a read or a write may wait before it fails with `TimedOut`; `none` means without a limit. A duration of 0 is
`Invalid`.

### `set_nonblocking` {#tcpstream-set_nonblocking}

```oof,item
pub u0 mut.set_nonblocking(u1 on) !NetErr
```

With `true`, reads and writes fail with `WouldBlock` instead of waiting. With `false`, they wait again.

### `set_nodelay`, `nodelay` {#tcpstream-set_nodelay}

```oof,item
pub u0 mut.set_nodelay(u1 on) !NetErr
pub u1 .nodelay() !NetErr
```

With `true`, small writes are sent at once. Otherwise the system may collect them for a short time to send fewer packets.

### `set_keepalive`, `keepalive` {#tcpstream-set_keepalive}

```oof,item
pub u0 mut.set_keepalive(u1 on) !NetErr
pub u1 .keepalive() !NetErr
```

With `true`, the system checks from time to time whether the other side still exists while no data is sent.

### `set_ttl`, `ttl` {#tcpstream-set_ttl}

```oof,item
pub u0 mut.set_ttl(u32 hops) !NetErr
pub u32 .ttl() !NetErr
```

How many routers a packet may pass before it is thrown away (the *time to live* of IPv4, the *hop limit* of IPv6).

### `take_error` {#tcpstream-take_error}

```oof,item
pub ?NetErr mut.take_error() !NetErr
```

The error that is waiting to be reported, or `none`. Tells how `connect_nonblocking` ended. The error is cleared.

### `TcpStream::close`, `TcpStream::try_close` {#tcpstream-close}

```oof,item
pub u0 close(Self s)
@nopanic pub u0 try_close(Self s) !NetErr
```

Closes the connection: `s->close()`. If closing fails, which is rare, `close` panics and `try_close` returns the error;
the connection is closed in either case.

## TCP servers

### `TcpListener` {#TcpListener}

```oof,item
pub struct TcpListener
```

Waits for connections at an address.

### `TcpListener::bind` {#tcplistener-bind}

```oof,item
pub TcpListener bind(SocketAddr addr) !NetErr
pub TcpListener bind(SocketAddr addr, u32 backlog) !NetErr
```

Listens at `addr`. With port 0, the system chooses a free port, which `local_addr` tells. With the address
`Ipv4Addr::unspecified()`, connections from other computers are accepted; with `Ipv4Addr::localhost()`, only those from
this one. If another program uses the address, the error is `AddrInUse`.

`backlog` is the number of connections that may wait to be accepted; without it, it is 128.

### `accept` {#tcplistener-accept}

```oof,item
pub (TcpStream, SocketAddr) mut.accept() !NetErr
```

Waits for the next connection and returns it with the address of the other side: `stream, peer := listener.accept()!`.

### `local_addr` {#tcplistener-local_addr}

```oof,item
pub SocketAddr .local_addr() !NetErr
```

The address the listener is bound to, with the actual port.

### `set_nonblocking` {#tcplistener-set_nonblocking}

```oof,item
pub u0 mut.set_nonblocking(u1 on) !NetErr
```

With `true`, `accept` fails with `WouldBlock` instead of waiting. Accepted connections wait in either case, until
`set_nonblocking` is called for them.

### `take_error` {#tcplistener-take_error}

```oof,item
pub ?NetErr mut.take_error() !NetErr
```

The error that is waiting to be reported, or `none`. The error is cleared.

### `TcpListener::close`, `TcpListener::try_close` {#tcplistener-close}

```oof,item
pub u0 close(Self l)
@nopanic pub u0 try_close(Self l) !NetErr
```

Stops listening: `l->close()`. Connections that were not accepted yet are refused. If closing fails, which is rare, `close`
panics and `try_close` returns the error.

## UDP

### `UdpSocket` {#UdpSocket}

```oof,item
pub struct UdpSocket
```

Sends and receives single packets, called *datagrams*. UDP has no connection: datagrams can get lost, arrive twice or in a
different order.

```oof
use std.io
use std.net::{ Ipv4Addr, SocketAddr, UdpSocket }

u8 main() {
    any_port := SocketAddr(Ipv4Addr::localhost(), 0)
    mut a := UdpSocket::bind(any_port)!!
    mut b := UdpSocket::bind(any_port)!!
    discard a.send_to(&[1, 2, 3], b.local_addr()!!)!!

    mut [u8; 100] buf = [0; 100]
    n, sender := b.recv_from(&mut buf)!!
    io::println(f"{n} bytes, from a: {sender == a.local_addr()!!}")
    0
}
```

```text
3 bytes, from a: true
```

### `UdpSocket::bind` {#udpsocket-bind}

```oof,item
pub UdpSocket bind(SocketAddr addr) !NetErr
```

A socket with the address `addr`. With port 0, the system chooses a free port.

### `send_to` {#udpsocket-send_to}

```oof,item
pub usize mut.send_to([]u8 bytes, SocketAddr to) !NetErr
```

Sends one datagram to `to` and returns its length. A datagram that is too large is `Invalid`.

### `recv_from`, `peek_from` {#udpsocket-recv_from}

```oof,item
pub (usize, SocketAddr) mut.recv_from([]mut u8 buf) !NetErr
pub (usize, SocketAddr) mut.peek_from([]mut u8 buf) !NetErr
```

Waits for a datagram and returns its length and its sender. What does not fit into `buf` is lost. `peek_from` leaves the
datagram in the queue, so the next call returns it again.

### `connect` {#udpsocket-connect}

```oof,item
pub u0 mut.connect(SocketAddr addr) !NetErr
```

Sets one partner, for `send` and `recv`. Datagrams of others are ignored then. Nothing is sent by this.

### `send` {#udpsocket-send}

```oof,item
pub usize mut.send([]u8 bytes) !NetErr
```

Sends one datagram to the partner set with `connect` (`NotConnected` without one). The error `Refused` can mean that an
earlier datagram found no receiver.

### `recv`, `peek` {#udpsocket-recv}

```oof,item
pub usize mut.recv([]mut u8 buf) !NetErr
pub usize mut.peek([]mut u8 buf) !NetErr
```

Like `recv_from` and `peek_from` for the partner set with `connect`. The result is the length.

### `local_addr`, `peer_addr` {#udpsocket-local_addr}

```oof,item
pub SocketAddr .local_addr() !NetErr
pub SocketAddr .peer_addr() !NetErr
```

The address of the socket, and that of the partner set with `connect` (`NotConnected` without one).

### `set_broadcast`, `broadcast` {#udpsocket-set_broadcast}

```oof,item
pub u0 mut.set_broadcast(u1 on) !NetErr
pub u1 .broadcast() !NetErr
```

Whether the socket may send to all computers of a network at once. Without permission, sending to such an address fails with
`Denied`.

### `join_multicast`, `leave_multicast` {#udpsocket-multicast}

```oof,item
pub u0 mut.join_multicast(Ipv4Addr group, Ipv4Addr iface) !NetErr
pub u0 mut.join_multicast(Ipv6Addr group, u32 iface) !NetErr
pub u0 mut.leave_multicast(Ipv4Addr group, Ipv4Addr iface) !NetErr
pub u0 mut.leave_multicast(Ipv6Addr group, u32 iface) !NetErr
```

Joins or leaves a *multicast group*, an address whose datagrams all members receive. `iface` chooses the network
interface: for IPv4 by its address, for IPv6 by its number. `0.0.0.0` and 0 leave the choice to the system.

### `set_multicast_loop`, `multicast_loop` {#udpsocket-set_multicast_loop}

```oof,item
pub u0 mut.set_multicast_loop(u1 on) !NetErr
pub u1 .multicast_loop() !NetErr
```

Whether the socket receives its own multicast datagrams. It does unless you turn this off.

### `set_multicast_ttl`, `multicast_ttl` {#udpsocket-set_multicast_ttl}

```oof,item
pub u0 mut.set_multicast_ttl(u32 hops) !NetErr
pub u32 .multicast_ttl() !NetErr
```

How many routers a multicast datagram may pass. The default is 1, which keeps it in the local network.

### `set_ttl`, `ttl` {#udpsocket-set_ttl}

```oof,item
pub u0 mut.set_ttl(u32 hops) !NetErr
pub u32 .ttl() !NetErr
```

How many routers any other datagram may pass.

### `set_read_timeout`, `set_write_timeout`, … {#udpsocket-timeouts}

```oof,item
pub u0 mut.set_read_timeout(?Duration t) !NetErr
pub ?Duration .read_timeout() !NetErr
pub u0 mut.set_write_timeout(?Duration t) !NetErr
pub ?Duration .write_timeout() !NetErr
```

How long receiving or sending may wait before it fails with `TimedOut`; `none` means without a limit. A duration of 0 is
`Invalid`.

### `set_nonblocking` {#udpsocket-set_nonblocking}

```oof,item
pub u0 mut.set_nonblocking(u1 on) !NetErr
```

With `true`, sending and receiving fail with `WouldBlock` instead of waiting.

### `take_error` {#udpsocket-take_error}

```oof,item
pub ?NetErr mut.take_error() !NetErr
```

The error that is waiting to be reported, or `none`. The error is cleared.

### `UdpSocket::close`, `UdpSocket::try_close` {#udpsocket-close}

```oof,item
pub u0 close(Self s)
@nopanic pub u0 try_close(Self s) !NetErr
```

Closes the socket: `s->close()`. If closing fails, which is rare, `close` panics and `try_close` returns the error.

## Unix domain sockets

Connections between programs on the same computer. Their address is a path in the file system, at most about 100 bytes
long; a longer one is `Invalid`.

```oof
use std.io
use std.fs::{ Path }
use std.net::{ UnixListener, UnixStream }

u8 main() {
    Path path = "example.sock"
    mut server := UnixListener::bind(path)!!
    mut client := UnixStream::connect(path)!!
    connection := server.accept()!!
    mut c := connection
    client.write_line("hello")!!
    client->close()

    mut text := new [char]
    c.read_text_to_end(&mut text)!!
    io::print(text)
    path.remove_file()!!
    0
}
```

```text
hello
```

### `UnixListener` {#UnixListener}

```oof,item
pub struct UnixListener
```

Waits for connections at a path.

### `UnixListener::bind` {#unixlistener-bind}

```oof,item
pub UnixListener bind([]char path) !NetErr
```

Creates the socket file `path` and listens there. If the path exists, the error is `AddrInUse`, also if the file was left
over from an earlier run; remove it first.

### `accept` {#unixlistener-accept}

```oof,item
pub UnixStream mut.accept() !NetErr
```

Waits for the next connection and returns it.

### `set_nonblocking` {#unixlistener-set_nonblocking}

```oof,item
pub u0 mut.set_nonblocking(u1 on) !NetErr
```

With `true`, `accept` fails with `WouldBlock` instead of waiting.

### `UnixListener::close`, `UnixListener::try_close` {#unixlistener-close}

```oof,item
pub u0 close(Self l)
@nopanic pub u0 try_close(Self l) !NetErr
```

Stops listening. The socket file stays; remove it with [`Path::remove_file`](fs.md#path-remove_file). If closing fails,
which is rare, `close` panics and `try_close` returns the error.

### `UnixStream` {#UnixStream}

```oof,item
pub struct UnixStream
```

A connection between two programs. The methods work like those of [`TcpStream`](#TcpStream).

### `UnixStream::connect` {#unixstream-connect}

```oof,item
pub UnixStream connect([]char path) !NetErr
```

Connects to the listener at `path`. The error is `NotFound` if there is no socket file, and `Refused` if nobody listens.

### `read` {#unixstream-read}

```oof,item
pub usize mut.read([]mut u8 buf) !NetErr
pub usize mut.read([]mut char buf) !NetErr
```

Waits for data and reads at most `buf.len` bytes. The result 0 means that the other side has closed the connection.

### `write` {#unixstream-write}

```oof,item
pub usize mut.write([]u8 bytes) !NetErr
pub usize mut.write([]char text) !NetErr
```

Writes from the start of the argument and returns the number of bytes written.

### `write_all` {#unixstream-write_all}

```oof,item
pub u0 mut.write_all([]u8 bytes) !NetErr
pub u0 mut.write_all([]char text) !NetErr
```

Writes everything.

### `shutdown` {#unixstream-shutdown}

```oof,item
pub u0 mut.shutdown(Shutdown how) !NetErr
```

Ends one direction of the connection, or both.

### `set_read_timeout`, `set_write_timeout` {#unixstream-set_read_timeout}

```oof,item
pub u0 mut.set_read_timeout(?Duration t) !NetErr
pub u0 mut.set_write_timeout(?Duration t) !NetErr
```

How long a read or a write may wait before it fails with `TimedOut`; `none` means without a limit.

### `set_nonblocking` {#unixstream-set_nonblocking}

```oof,item
pub u0 mut.set_nonblocking(u1 on) !NetErr
```

With `true`, reads and writes fail with `WouldBlock` instead of waiting.

### `UnixStream::close`, `UnixStream::try_close` {#unixstream-close}

```oof,item
pub u0 close(Self s)
@nopanic pub u0 try_close(Self s) !NetErr
```

Closes the connection. If closing fails, which is rare, `close` panics and `try_close` returns the error.

## Addresses with a port

### `SocketAddr` {#SocketAddr}

```oof,item
@copy @impl(Eq, Hash)
pub struct SocketAddr
```

An IP address and a port. It is written `127.0.0.1:80`, or `[::1]:80` for IPv6, both when it is printed and for `parse`.

A link-local IPv6 address (one that is only valid in the local network) also needs a *scope id*, the number of the network
interface: `[fe80::1%2]:80`.

### `SocketAddr()` {#socketaddr-init}

```oof,item
pub Self init(IpAddr ip, u16 port)
pub Self init(Ipv4Addr ip, u16 port)
pub Self init(Ipv6Addr ip, u16 port)
```

The address made of `ip` and `port`: `SocketAddr(Ipv4Addr::localhost(), 8080)`.

### `SocketAddr::parse` {#socketaddr-parse}

```oof,item
pub Self parse([]char text) !NetErr
```

The address written in `text`. Anything else is `Invalid`, also a host name; use [`resolve`](#resolve) for names.

### `ip`, `port`, `scope_id` {#socketaddr-ip}

```oof,item
pub IpAddr .ip()
pub u16 .port()
pub u32 .scope_id()
```

The parts of the address. The scope id is 0 if there is none.

### `with_port`, `with_scope_id` {#socketaddr-with_port}

```oof,item
pub SocketAddr .with_port(u16 port)
pub SocketAddr .with_scope_id(u32 scope_id)
```

The same address with another port or scope id. IPv4 addresses ignore the scope id.

### `is_ipv4`, `is_ipv6` {#socketaddr-is_ipv4}

```oof,item
pub u1 .is_ipv4()
pub u1 .is_ipv6()
```

Whether the IP address is an IPv4 or an IPv6 address.

### `resolve` {#resolve}

```oof,item
pub [SocketAddr] resolve([]char host, u16 port) !NetErr
```

The addresses of the host `host`, with the port `port`, the preferred one first. Asks name servers and waits for the
answer. The error is `NotFound` if the name is unknown.

## IP addresses

`parse` of these types fails with `Invalid` if the text is not an address.

### `IpAddr` {#IpAddr}

```oof,item
@copy @impl(Eq, Hash)
pub enum IpAddr(
    /// An IPv4 address.
    V4(Ipv4Addr addr),
    /// An IPv6 address.
    V6(Ipv6Addr addr),
)
```

An IPv4 or an IPv6 address.

### `IpAddr(text)` {#ipaddr-init}

```oof,item
pub Self init([]char text: IpAddr::is_valid(text))
```

The address written in `text`, which must be one: `IpAddr("127.0.0.1")`. The compiler checks a
[constant](../../language-reference/book/conditions.html#constant-arguments) text, so `IpAddr("127.0.0")` is a compile error.
For a text that may be wrong, use `IpAddr::parse`, and for the name of a host [`resolve`](#resolve).

### `IpAddr::is_valid` {#ipaddr-is_valid}

```oof,item
@pure pub u1 is_valid([]char text)
```

Whether `text` is an IPv4 or IPv6 address, as `IpAddr::parse` reads it.

### `IpAddr::parse` {#ipaddr-parse}

```oof,item
pub IpAddr parse([]char text) !NetErr
```

The address written in `text`.

### `is_ipv4`, `is_ipv6` {#ipaddr-is_ipv4}

```oof,item
pub u1 .is_ipv4()
pub u1 .is_ipv6()
```

Which kind of address it is.

### `is_loopback`, `is_unspecified`, `is_multicast` {#ipaddr-is_loopback}

```oof,item
pub u1 .is_loopback()
pub u1 .is_unspecified()
pub u1 .is_multicast()
```

Whether the address belongs to one of these [special ranges](#ipv4addr-is_loopback).

### `Ipv4Addr` {#Ipv4Addr}

```oof,item
@copy @impl(Eq, Hash)
pub struct Ipv4Addr
```

An IPv4 address, printed as `192.168.0.1`.

```oof
use std.io
use std.net::{ Ipv4Addr }

u8 main() {
    a := Ipv4Addr(192, 168, 0, 1)
    io::println(f"{a} {a.is_private()}")
    io::println(Ipv4Addr::parse("127.0.0.1")!!.is_loopback())
    0
}
```

```text
192.168.0.1 true
true
```

### `Ipv4Addr()` {#ipv4addr-init}

```oof,item
pub Self init(u8 a, u8 b, u8 c, u8 d)
```

The address `a.b.c.d`.

### `Ipv4Addr::parse` {#ipv4addr-parse}

```oof,item
pub Self parse([]char text) !NetErr
```

The address written in `text` as four decimal numbers. Numbers with leading zeros (`01`) are not accepted, because some
programs read them as octal.

### `Ipv4Addr::localhost`, `Ipv4Addr::unspecified`, `Ipv4Addr::broadcast` {#ipv4addr-localhost}

```oof,item
pub Self localhost()
pub Self unspecified()
pub Self broadcast()
```

Special addresses: `127.0.0.1`, this computer; `0.0.0.0`, all network interfaces of this computer, for `bind`; and
`255.255.255.255`, all computers of the local network.

### `octets` {#ipv4addr-octets}

```oof,item
pub [u8; 4] .octets()
```

The four numbers of the address.

### `Ipv4Addr::from_bits`, `to_bits` {#ipv4addr-from_bits}

```oof,item
pub Self from_bits(u32 bits)
pub u32 .to_bits()
```

Convert from and to a 32-bit number, whose highest byte is the first number of the address: `0x7f000001` is `127.0.0.1`.

### `is_loopback`, `is_private`, … {#ipv4addr-is_loopback}

```oof,item
pub u1 .is_loopback()
pub u1 .is_unspecified()
pub u1 .is_private()
pub u1 .is_link_local()
pub u1 .is_multicast()
pub u1 .is_broadcast()
```

Whether the address belongs to a special range:

- *loopback*: this computer, `127.0.0.0/8`,
- *unspecified*: `0.0.0.0`,
- *private*: networks that are not part of the internet, `10.0.0.0/8`, `172.16.0.0/12` and `192.168.0.0/16`,
- *link-local*: valid only in the local network, `169.254.0.0/16`,
- *multicast*: groups of receivers, `224.0.0.0/4`,
- *broadcast*: `255.255.255.255`.

### `to_ipv6_mapped` {#ipv4addr-to_ipv6_mapped}

```oof,item
pub Ipv6Addr .to_ipv6_mapped()
```

The IPv6 address that stands for this IPv4 address, `::ffff:192.168.0.1`.

### `Ipv6Addr` {#Ipv6Addr}

```oof,item
@copy @impl(Eq, Hash)
pub struct Ipv6Addr
```

An IPv6 address, printed in the short form: `2001:db8::1`.

### `Ipv6Addr()` {#ipv6addr-init}

```oof,item
pub Self init(u16 a, u16 b, u16 c, u16 d, u16 e, u16 f, u16 g, u16 h)
```

The address with the eight groups `a` to `h`: `Ipv6Addr(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1)`.

### `Ipv6Addr::parse` {#ipv6addr-parse}

```oof,item
pub Self parse([]char text) !NetErr
```

The address written in `text`: groups in upper or lower case, `::` for groups of zeros, and an IPv4 address at the end if
wanted. A scope id (`%2`) belongs to a [`SocketAddr`](#SocketAddr) and is not accepted.

### `Ipv6Addr::localhost`, `Ipv6Addr::unspecified` {#ipv6addr-localhost}

```oof,item
pub Self localhost()
pub Self unspecified()
```

Special addresses: `::1`, this computer, and `::`, all network interfaces of this computer, for `bind`.

### `segments` {#ipv6addr-segments}

```oof,item
pub [u16; 8] .segments()
```

The eight groups of the address.

### `Ipv6Addr::from_bits`, `hi`, `lo` {#ipv6addr-from_bits}

```oof,item
pub Self from_bits(u64 hi, u64 lo)
pub u64 .hi()
pub u64 .lo()
```

Convert from and to two 64-bit numbers, the first and the second half of the address.

### `is_loopback`, `is_multicast`, … {#ipv6addr-is_loopback}

```oof,item
pub u1 .is_loopback()
pub u1 .is_unspecified()
pub u1 .is_multicast()
pub u1 .is_unicast_link_local()
pub u1 .is_unique_local()
```

Whether the address belongs to a special range:

- *loopback*: this computer, `::1`,
- *unspecified*: `::`,
- *multicast*: groups of receivers, `ff00::/8`,
- *link-local*: valid only in the local network, `fe80::/10`,
- *unique local*: private networks, `fc00::/7`.

### `to_ipv4_mapped` {#ipv6addr-to_ipv4_mapped}

```oof,item
pub ?Ipv4Addr .to_ipv4_mapped()
```

The IPv4 address this address stands for (`::ffff:192.168.0.1`), or `none` for any other address.

## Waiting for several sockets

### `PollSet` {#PollSet}

```oof,item
pub struct PollSet
```

A list of sockets to wait for at the same time. A program that serves many connections on one thread waits with `wait`
until something happens and then handles the sockets that are ready.

```oof
use std.io
use std.net::{ Interest, Ipv4Addr, PollSet, SocketAddr, UdpSocket }
use std.time::{ Duration }

u8 main() {
    any_port := SocketAddr(Ipv4Addr::localhost(), 0)
    mut a := UdpSocket::bind(any_port)!!
    b := UdpSocket::bind(any_port)!!
    discard a.send_to(&[1, 2, 3], b.local_addr()!!)!!

    mut set := PollSet()
    index_a := set.add(&a, Interest::Read)
    index_b := set.add(&b, Interest::Read)
    n := set.wait(Duration::from_secs(5))!!
    io::println(f"{n} ready")
    io::println(f"a: {set.readiness(index_a).readable}, b: {set.readiness(index_b).readable}")
    0
}
```

```text
1 ready
a: false, b: true
```

The set does not own the sockets. Remove a socket from the set before you close it.

### `PollSet()` {#pollset-init}

```oof,item
pub Self init()
```

An empty set.

### `add` {#pollset-add}

```oof,item
pub usize mut.add[S: AsFd](&S source, Interest i)
```

Adds a socket and says what to wait for. Returns the index of the entry; it stays the same until `clear`.

### `add_fd` {#pollset-add_fd}

```oof,item
pub usize mut.add_fd(i32 fd, Interest i)
```

Adds a file descriptor of the operating system, for example that of a pipe.

### `set_interest` {#pollset-set_interest}

```oof,item
pub u0 mut.set_interest(usize index, Interest i)
```

Changes what to wait for. An index that is not in the set is ignored.

### `remove` {#pollset-remove}

```oof,item
pub u0 mut.remove(usize index)
```

Stops waiting for an entry. The other entries keep their indices.

### `clear` {#pollset-clear}

```oof,item
pub u0 mut.clear()
```

Removes all entries. New ones are numbered from 0 again.

### `len` {#pollset-len}

```oof,item
pub usize .len()
```

The number of entries, including removed ones.

### `wait` {#pollset-wait}

```oof,item
pub usize mut.wait(?Duration timeout) !NetErr
```

Waits until at least one entry is ready and returns the number of ready entries, or 0 if `timeout` is over first. `none`
waits without a limit, and a duration of 0 only looks at the current state.

### `readiness` {#pollset-readiness}

```oof,item
pub Readiness .readiness(usize index)
```

What the last `wait` found out about an entry.

### `Interest` {#Interest}

```oof,item
@copy @impl(Eq)
pub enum Interest(
    /// Data to read, or a connection to accept.
    Read,
    /// Room to write, or a finished non-blocking connect.
    Write,
    /// Both.
    ReadWrite,
)
```

What to wait for.

### `Readiness` {#Readiness}

```oof,item
@copy @impl(Eq, Fmt)
pub struct Readiness(pub u1 readable, pub u1 writable, pub u1 hangup, pub u1 error)
```

The state of an entry after `wait`:

- `readable`: reading or accepting does not have to wait. There may also be nothing left to read because the other side has
  closed the connection.
- `writable`: writing does not have to wait, or a `connect_nonblocking` has ended.
- `hangup`: the other side has closed the connection.
- `error`: there is an error, see `take_error`, or the descriptor is not open.

## Working with descriptors

The operating system identifies an open socket by a number, its *file descriptor*. Libraries that work together with
other systems, for example with a C library, need it.

### `AsFd` {#AsFd}

```oof,item
pub trait AsFd {
    /// The descriptor, still owned by the value: it must not be closed through it.
    i32 .as_fd()
}
```

A type with a file descriptor. All sockets of this module implement it. The socket remains the owner; don't close the
descriptor.

### `into_fd` {#into_fd}

```oof,item
pub i32 into_fd(Self s)
pub i32 into_fd(Self l)
pub i32 into_fd(Self s)
pub i32 into_fd(Self s)
pub i32 into_fd(Self l)
```

Gives up the socket without closing it and returns its descriptor, which now belongs to the caller: `s->into_fd()`.

### `from_fd` {#from_fd}

```oof,item
pub unsafe TcpStream from_fd(i32 fd)
pub unsafe TcpListener from_fd(i32 fd)
pub unsafe UdpSocket from_fd(i32 fd)
pub unsafe UnixStream from_fd(i32 fd)
pub unsafe UnixListener from_fd(i32 fd)
```

A socket for an open descriptor. These functions are [unsafe](../../language-reference/book/unsafe.html): the descriptor
must belong to a socket of the right kind, nothing else may use or close it, and the option `SO_LINGER` must not be set.

## Errors

### `NetErr` {#NetErr}

```oof,item
@copy
pub enum NetErr(
    Refused, Reset, Aborted, TimedOut, AddrInUse, AddrNotAvailable, Unreachable, NotConnected, BrokenPipe,
    WouldBlock, Interrupted, NotFound, Denied, TooMany, Invalid, Unsupported, Other,
)
```

Why a network operation failed. The type is declared in [`sal.net`](sal.md#salnet).

- `Refused`: nothing listens at the address. For UDP: an earlier datagram found no receiver.
- `Reset`, `Aborted`: the other side or the network has ended the connection.
- `TimedOut`: a timeout is over, or the other computer or the name servers did not answer.
- `AddrInUse`: another socket uses the address, or the path of a Unix socket exists.
- `AddrNotAvailable`: the address does not belong to this computer.
- `Unreachable`: there is no way to the other computer.
- `NotConnected`: the socket is not connected.
- `BrokenPipe`: the other side has closed the connection.
- `WouldBlock`: a non-blocking socket would have to wait.
- `Interrupted`: a signal interrupted the call.
- `NotFound`: the host name is unknown, or there is no Unix socket at the path.
- `Denied`: not allowed, for example a port below 1024.
- `TooMany`: the program has too many files and sockets open.
- `Invalid`: a wrong argument, such as a text that is not an address.
- `Unsupported`: the system does not support this kind of address or option.
- `Other`: anything else.
