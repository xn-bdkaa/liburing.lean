/-!
# IoUring.Raw

Thin bindings to [liburing](https://github.com/axboe/liburing), close to 1:1
with the C API: `UInt64` user data, `Int32` results (`-errno` on failure).
A typed layer is meant to be built on top of this module.

Every `prep*` call queues one submission queue entry (SQE). If the submission
queue is full, pending entries are submitted first, except in the middle of a
linked chain, where `prep*` fails with `EBUSY` instead of splitting the chain.
Nothing reaches the kernel until `submit`/`submitAndWait` (or such an
automatic flush).

Every `prep*` returns the new operation's `OpId`, which identifies it to
`prepCancel`, `prepTimeoutRemove` and `prepTimeoutUpdate`, and is reported
back in `Cqe.opId`. `userData` is carried through untouched for the caller.

Buffers and paths passed to `prep*` are kept alive by the ring until the
matching completion is reaped with `waitCqe`/`peekCqe`; buffers are handed
back in `Cqe.buffers`.

A `Ring` is not thread-safe: do not use one ring from several threads at once.
-/

namespace IoUring.Raw

/-- liburing version this library was compiled against. -/
@[extern "lean_io_uring_major_version"] opaque majorVersion : Unit → UInt32
@[extern "lean_io_uring_minor_version"] opaque minorVersion : Unit → UInt32

/-- Diagnostics: op records currently alive across all rings, i.e. ops
prepared but not yet retired (plus any deliberately leaked by a ring that
could not be torn down safely). Useful for leak checks in tests. -/
@[extern "lean_io_uring_live_ops"] opaque liveOpRecords : IO USize

/-! ## Constants -/

/-- `AT_FDCWD`: resolve relative paths against the current directory. -/
def atFdcwd : Int32 := -100

/-- Use (and advance) the file's current position instead of an explicit offset. -/
def currentPos : UInt64 := UInt64.ofNat (2^64 - 1)

/-!
Per-SQE flags (`IOSQE_*`), the last argument of every `prep*`.
`BUFFER_SELECT` is set by the `*Select` preps themselves, and
`CQE_SKIP_SUCCESS` is not supported; passing either fails with `EINVAL`.
-/
namespace SqeFlags
/-- The op's `fd` argument is an index into the ring's registered files
(`Ring.registerFiles`), not a regular descriptor. -/
def fixedFile  : UInt8 := 0x01
/-- Start only after all previously submitted SQEs have completed. -/
def ioDrain    : UInt8 := 0x02
/-- Link the next SQE: it starts after this one completes, and is cancelled
(`-ECANCELED`) if this one fails. -/
def ioLink     : UInt8 := 0x04
/-- Like `ioLink`, but the chain continues even if this one fails. -/
def ioHardlink : UInt8 := 0x08
/-- Always issue from an io-wq worker instead of trying inline first. -/
def async      : UInt8 := 0x10
end SqeFlags

/-! `open(2)` flags. The first group has the same values on every supported
architecture (the C shim asserts them); the rest differ between x86-64 and
aarch64, so their values come from the C headers at run time. -/
namespace OpenFlags
@[extern "lean_io_uring_open_flag"] private opaque cFlag (which : UInt8) : UInt32
def rdonly   : UInt32 := 0o0
def wronly   : UInt32 := 0o1
def rdwr     : UInt32 := 0o2
def creat    : UInt32 := 0o100
def excl     : UInt32 := 0o200
def trunc    : UInt32 := 0o1000
def append   : UInt32 := 0o2000
def nonblock : UInt32 := 0o4000
def cloexec  : UInt32 := 0o2000000
def directory : UInt32 := cFlag 0
def nofollow  : UInt32 := cFlag 1
def direct    : UInt32 := cFlag 2
def path      : UInt32 := cFlag 3
/-- `O_TMPFILE` (includes `O_DIRECTORY`): an unnamed file in the given directory. -/
def tmpfile   : UInt32 := cFlag 4
def noatime   : UInt32 := cFlag 5
def sync      : UInt32 := cFlag 6
def dsync     : UInt32 := cFlag 7
end OpenFlags

/-- `openat2` arguments (`struct open_how`). -/
structure OpenHow where
  flags : UInt64 := 0
  mode : UInt64 := 0
  /-- `ResolveFlags` restricting path resolution. -/
  resolve : UInt64 := 0
  deriving Repr, Inhabited

/-! `RESOLVE_*` flags for `OpenHow.resolve`. -/
namespace ResolveFlags
def noXdev       : UInt64 := 0x01
def noMagiclinks : UInt64 := 0x02
def noSymlinks   : UInt64 := 0x04
/-- Fail (`-EXDEV`) if resolution would leave the starting directory. -/
def beneath      : UInt64 := 0x08
/-- Treat the starting directory as `/`. -/
def inRoot       : UInt64 := 0x10
end ResolveFlags

/-! `RENAME_*` flags for `prepRenameat`. -/
namespace RenameFlags
def noreplace : UInt32 := 1
def exchange  : UInt32 := 2
end RenameFlags

/-! `POSIX_FADV_*` advice for `prepFadvise`. -/
namespace FadviseAdvice
def normal     : UInt32 := 0
def random     : UInt32 := 1
def sequential : UInt32 := 2
def willneed   : UInt32 := 3
def dontneed   : UInt32 := 4
def noreuse    : UInt32 := 5
end FadviseAdvice

/-! `SYNC_FILE_RANGE_*` flags for `prepSyncFileRange`. -/
namespace SyncFileRangeFlags
def waitBefore : UInt32 := 1
def write      : UInt32 := 2
def waitAfter  : UInt32 := 4
end SyncFileRangeFlags

/-! `SPLICE_F_*` flags for `prepSplice` / `prepTee`. -/
namespace SpliceFlags
def move     : UInt32 := 1
def nonblock : UInt32 := 2
def more     : UInt32 := 4
def gift     : UInt32 := 8
end SpliceFlags

/-! Poll event bits (`POLL*`) for `prepPollAdd` & co.; `Cqe.res` reports the ready ones. -/
namespace PollMask
def «in»  : UInt32 := 0x01
def pri   : UInt32 := 0x02
def out   : UInt32 := 0x04
def err   : UInt32 := 0x08
def hup   : UInt32 := 0x10
def nval  : UInt32 := 0x20
def rdhup : UInt32 := 0x2000
end PollMask

/-! Flags for `prepPollUpdate`. -/
namespace PollFlags
/-- Make (or keep) the poll multishot. -/
def multi : UInt32 := 0x01
/-- Level-triggered instead of edge-triggered. -/
def level : UInt32 := 0x08
end PollFlags

/-! `AT_*` flags for `prepStatx`. -/
namespace AtFlags
def symlinkNofollow : UInt32 := 0x100
/-- `prepUnlinkat`: remove a directory. -/
def removedir       : UInt32 := 0x200
/-- `prepLinkat`: follow a symlink in the old path. -/
def symlinkFollow   : UInt32 := 0x400
def emptyPath       : UInt32 := 0x1000
end AtFlags

/-! `STATX_*` mask bits for `prepStatx`. -/
namespace StatxMask
def basicStats : UInt32 := 0x7ff
def btime      : UInt32 := 0x800
end StatxMask

/-! `IORING_FSYNC_*` flags for `prepFsync`. -/
namespace FsyncFlags
def datasync : UInt32 := 1
end FsyncFlags

/-! `FALLOC_FL_*` modes for `prepFallocate`. -/
namespace FallocateMode
def keepSize  : UInt32 := 0x01
def punchHole : UInt32 := 0x02
def zeroRange : UInt32 := 0x10
end FallocateMode

/-! Timeout flags (`IORING_TIMEOUT_*`) for `prepTimeout`, `prepLinkTimeout`, `prepTimeoutUpdate`. -/
namespace TimeoutFlags
/-- The timeout is an absolute time on the chosen clock, not a duration. -/
def abs          : UInt32 := 0x01
/-- Use `CLOCK_BOOTTIME` (default: `CLOCK_MONOTONIC`). -/
def boottime     : UInt32 := 0x04
/-- Use `CLOCK_REALTIME`. -/
def realtime     : UInt32 := 0x08
/-- Expiry does not count as a failure: `res` is still `-ETIME`, but an
SQE linked after the timeout (`SqeFlags.ioLink`) runs instead of being
cancelled. -/
def etimeSuccess : UInt32 := 0x20
/-- Fire repeatedly (every period; `count` times, or forever if 0). -/
def multishot    : UInt32 := 0x40
end TimeoutFlags

/-! Cancel flags (`IORING_ASYNC_CANCEL_*`) for `prepCancel`. -/
namespace CancelFlags
/-- Cancel every op matching the target, not just the first. -/
def all : UInt32 := 0x01
/-- Ignore the target and cancel any (with `all`: every) in-flight op. -/
def any : UInt32 := 0x04
end CancelFlags

/-! Error numbers that io_uring results commonly carry (negated in `Cqe.res`). -/
namespace Errno
def eperm        : Int32 := 1
def enoent       : Int32 := 2
def eintr        : Int32 := 4
def enxio        : Int32 := 6
def ebadf        : Int32 := 9
def eagain       : Int32 := 11
def eacces       : Int32 := 13
def ebusy        : Int32 := 16
def eexist       : Int32 := 17
def exdev        : Int32 := 18
def enotdir      : Int32 := 20
def eisdir       : Int32 := 21
def einval       : Int32 := 22
def epipe        : Int32 := 32
def enotempty    : Int32 := 39
def etime        : Int32 := 62
def ebadfd       : Int32 := 77
def emsgsize     : Int32 := 90
def eopnotsupp   : Int32 := 95
def eaddrinuse   : Int32 := 98
def econnreset   : Int32 := 104
def enobufs      : Int32 := 105
def enotconn     : Int32 := 107
def econnrefused : Int32 := 111
def ealready     : Int32 := 114
def ecanceled    : Int32 := 125
end Errno

/-! ## Completions -/

/--
Identifies a queued operation within its ring. Assigned by `prep*` from a
per-ring counter starting at 1, so ids are never reused.
-/
structure OpId where
  val : UInt64
  deriving BEq, Hashable, Ord, Repr, Inhabited

instance : ToString OpId := ⟨fun i => s!"op#{i.val}"⟩

/-- A completion queue entry, copied out of the ring (already marked as seen). -/
structure Cqe where
  /-- Buffers returned to the caller:
  * `prepRead`/`prepWrite`/`prepStatx`: one buffer;
  * `prepReadv`/`prepWritev`: the buffer array;
  * other ops: empty.

  After a successful read, buffer sizes reflect the bytes read. -/
  buffers : Array ByteArray := #[]
  userData : UInt64
  /-- The op this completion belongs to, as returned by its `prep*`. -/
  opId : OpId
  /-- Result of the operation; negative values are `-errno`. -/
  res : Int32
  flags : UInt32
  deriving Inhabited

/-- The first returned buffer, for single-buffer ops. -/
def Cqe.buffer? (c : Cqe) : Option ByteArray := c.buffers[0]?

instance : Repr Cqe where
  reprPrec c _ :=
    s!"\{ opId := {c.opId}, userData := {c.userData}, res := {c.res}, flags := {c.flags}, " ++
    s!"buffers := {c.buffers.map (·.size)} bytes }"

@[extern "lean_io_uring_check_res"]
private opaque checkRes (res : Int32) : IO UInt32

/-- The non-negative result, or an `IO.Error` decoded from `-res`. -/
def Cqe.check (c : Cqe) : IO UInt32 := checkRes c.res

/-! ## statx -/

structure StatxTimestamp where
  sec : Int64
  nsec : UInt32
  deriving Repr, BEq, Inhabited

/-- Decoded `struct statx`. Fields not requested in the mask may be zero. -/
structure Statx where
  mask : UInt32
  blksize : UInt32
  attributes : UInt64
  nlink : UInt32
  uid : UInt32
  gid : UInt32
  mode : UInt16
  ino : UInt64
  size : UInt64
  blocks : UInt64
  attributesMask : UInt64
  atime : StatxTimestamp
  btime : StatxTimestamp
  ctime : StatxTimestamp
  mtime : StatxTimestamp
  rdevMajor : UInt32
  rdevMinor : UInt32
  devMajor : UInt32
  devMinor : UInt32
  deriving Repr, Inhabited

namespace Statx

-- Little-endian decoding; the C shim statically asserts the layout.
private def u8 (b : ByteArray) (o : Nat) : UInt64 := (b.get! o).toUInt64
private def u64 (b : ByteArray) (o : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc i => acc ||| (u8 b (o + i) <<< (8 * i).toUInt64)) 0
private def u32 (b : ByteArray) (o : Nat) : UInt32 :=
  ((List.range 4).foldl (fun acc i => acc ||| (u8 b (o + i) <<< (8 * i).toUInt64)) 0).toUInt32
private def u16 (b : ByteArray) (o : Nat) : UInt16 :=
  (u8 b o ||| (u8 b (o + 1) <<< 8)).toUInt16
private def ts (b : ByteArray) (o : Nat) : StatxTimestamp :=
  { sec := (u64 b o).toInt64, nsec := u32 b (o + 8) }

/-- Decode the buffer returned by a successful `prepStatx`. -/
def ofBytes? (b : ByteArray) : Option Statx :=
  if b.size < 256 then none else some {
    mask := u32 b 0, blksize := u32 b 4, attributes := u64 b 8,
    nlink := u32 b 16, uid := u32 b 20, gid := u32 b 24, mode := u16 b 28,
    ino := u64 b 32, size := u64 b 40, blocks := u64 b 48, attributesMask := u64 b 56,
    atime := ts b 64, btime := ts b 80, ctime := ts b 96, mtime := ts b 112,
    rdevMajor := u32 b 128, rdevMinor := u32 b 132,
    devMajor := u32 b 136, devMinor := u32 b 140 }

end Statx

/-! ## Sockets -/

/-! Address families (`AF_*`). -/
namespace AddressFamily
def unix  : UInt32 := 1
def inet  : UInt32 := 2
def inet6 : UInt32 := 10
end AddressFamily

/-! Socket types (`SOCK_*`); `nonblock` and `cloexec` may be or-ed into the type. -/
namespace SockType
def stream    : UInt32 := 1
def dgram     : UInt32 := 2
def seqpacket : UInt32 := 5
def nonblock  : UInt32 := 0o4000
def cloexec   : UInt32 := 0o2000000
end SockType

/-! `send`/`recv` flags (`MSG_*`). -/
namespace MsgFlags
def peek     : UInt32 := 0x02
def dontwait : UInt32 := 0x40
def waitall  : UInt32 := 0x100
def nosignal : UInt32 := 0x4000
/-- In `RecvMsg.flags`: the datagram was longer than the buffer. -/
def trunc    : UInt32 := 0x20
/-- In `RecvMsg.flags`: control data was truncated. -/
def ctrunc   : UInt32 := 0x08
end MsgFlags

/-! Socket option levels and names for `Sys.setsockopt` / `prepSetsockopt` & co.
Integer options are 4-byte little-endian values (`SockOpt.ofInt` / `toInt?`). -/
namespace SockOpt
def solSocket   : UInt32 := 1
def ipprotoTcp  : UInt32 := 6
def ipprotoIpv6 : UInt32 := 41
def reuseaddr   : UInt32 := 2
def type        : UInt32 := 3
def error       : UInt32 := 4
def sndbuf      : UInt32 := 7
def rcvbuf      : UInt32 := 8
def keepalive   : UInt32 := 9
def reuseport   : UInt32 := 15
/-- At level `ipprotoTcp`. -/
def tcpNodelay  : UInt32 := 1
/-- At level `ipprotoIpv6`. -/
def ipv6V6only  : UInt32 := 26

def ofInt (v : Int32) : ByteArray :=
  let u := v.toUInt32
  ⟨#[u.toUInt8, (u >>> 8).toUInt8, (u >>> 16).toUInt8, (u >>> 24).toUInt8]⟩

def toInt? (b : ByteArray) : Option Int32 :=
  if b.size < 4 then none else
  some ((b.get! 0).toUInt32 ||| ((b.get! 1).toUInt32 <<< 8) |||
        ((b.get! 2).toUInt32 <<< 16) ||| ((b.get! 3).toUInt32 <<< 24)).toInt32
end SockOpt

/-! `shutdown` modes. -/
namespace ShutdownHow
def rd   : UInt32 := 0
def wr   : UInt32 := 1
def rdwr : UInt32 := 2
end ShutdownHow

/-! CQE flags (`IORING_CQE_F_*`) found in `Cqe.flags`. -/
namespace CqeFlags
/-- The op consumed a provided buffer (`*Select` ops); its data is in `Cqe.buffers`. -/
def buffer       : UInt32 := 0x01
/-- More completions will follow for this op (multishot). -/
def more         : UInt32 := 0x02
/-- After a socket receive: more data is waiting on the socket. -/
def sockNonempty : UInt32 := 0x04
end CqeFlags

/-! Opcodes (`IORING_OP_*`) of the operations bound here, for `Ring.opSupported`.
The C shim statically asserts these values. -/
namespace Opcode
def nop : UInt8 := 0
def readv : UInt8 := 1
def writev : UInt8 := 2
def fsync : UInt8 := 3
def readFixed : UInt8 := 4
def writeFixed : UInt8 := 5
def timeout : UInt8 := 11
def timeoutRemove : UInt8 := 12
def accept : UInt8 := 13
def asyncCancel : UInt8 := 14
def linkTimeout : UInt8 := 15
def connect : UInt8 := 16
def fallocate : UInt8 := 17
def openat : UInt8 := 18
def close : UInt8 := 19
def statx : UInt8 := 21
def read : UInt8 := 22
def write : UInt8 := 23
def send : UInt8 := 26
def recv : UInt8 := 27
def shutdown : UInt8 := 34
def socket : UInt8 := 45
/-- Linux 6.11+. -/
def bind : UInt8 := 56
/-- Linux 6.11+. -/
def listen : UInt8 := 57
def pollAdd : UInt8 := 6
def pollRemove : UInt8 := 7
def syncFileRange : UInt8 := 8
def sendmsg : UInt8 := 9
def recvmsg : UInt8 := 10
def fadvise : UInt8 := 24
def openat2 : UInt8 := 28
def splice : UInt8 := 30
def tee : UInt8 := 33
def renameat : UInt8 := 35
def unlinkat : UInt8 := 36
def mkdirat : UInt8 := 37
def symlinkat : UInt8 := 38
def linkat : UInt8 := 39
/-- Carries `prepSetsockopt` / `prepGetsockopt` (Linux 6.7+ for those). -/
def uringCmd : UInt8 := 46
/-- Linux 6.9+. -/
def ftruncate : UInt8 := 55
/-- Recent kernels only. -/
def pipe : UInt8 := 62
end Opcode

/--
A socket address. Encoded to and decoded from the kernel's `struct sockaddr_*`
layouts by `toBytes` / `ofBytes?` (little-endian hosts; the C shim asserts it).
IPv4 addresses are host-order `UInt32`s, e.g. `0x7f000001` for 127.0.0.1.
-/
inductive SockAddr where
  | inet (addr : UInt32) (port : UInt16)
  | inet6 (addr : ByteArray) (port : UInt16) (flowinfo : UInt32 := 0) (scopeId : UInt32 := 0)
  /-- A path; one starting with `'\x00'` is an abstract socket name.
  The empty path is an unnamed socket (e.g. an unbound client's peer address). -/
  | unix (path : String)
  deriving Inhabited

namespace SockAddr

private def be16 (v : UInt16) : List UInt8 := [(v >>> 8).toUInt8, v.toUInt8]
private def be32 (v : UInt32) : List UInt8 :=
  [(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]
private def le32 (v : UInt32) : List UInt8 := (be32 v).reverse

def loopback : UInt32 := 0x7f000001

/-- Encode as a `struct sockaddr_in` / `sockaddr_in6` / `sockaddr_un`.
For `.inet6`, the address is zero-padded / truncated to exactly 16 bytes —
use `inet6?` if you want a validated 16-byte address instead. -/
def toBytes : SockAddr → ByteArray
  | .inet a p => ⟨#[2, 0] ++ (be16 p ++ be32 a ++ List.replicate 8 0).toArray⟩
  | .inet6 a p fl sc =>
    -- ByteArray indexing instead of a 16+ cell List: pad/truncate to 16 bytes.
    let addr : ByteArray := ⟨Array.range 16 |>.map fun i => if i < a.size then a.get! i else 0⟩
    ⟨#[10, 0] ++ (be16 p ++ be32 fl).toArray⟩ ++ addr ++ ⟨(le32 sc).toArray⟩
  | .unix path =>
    let b := path.toUTF8
    let nul := if path.isEmpty || path.front == '\x00' then [] else [0]
    ⟨#[1, 0] ++ b.data ++ nul.toArray⟩

/-- Validated IPv6 constructor: the address must be exactly 16 bytes. -/
def inet6? (addr : ByteArray) (port : UInt16) (flowinfo : UInt32 := 0) (scopeId : UInt32 := 0) :
    Option SockAddr :=
  if addr.size == 16 then some (.inet6 addr port flowinfo scopeId) else none

private def get (b : ByteArray) (i : Nat) : UInt32 := (b.get! i).toUInt32
private def rd16 (b : ByteArray) (i : Nat) : UInt16 := ((get b i <<< 8) ||| get b (i + 1)).toUInt16
private def rd32 (b : ByteArray) (i : Nat) : UInt32 :=
  (get b i <<< 24) ||| (get b (i + 1) <<< 16) ||| (get b (i + 2) <<< 8) ||| get b (i + 3)

-- sin6_scope_id is in host (little-endian) order
private def rdLe32 (b : ByteArray) (i : Nat) : UInt32 :=
  get b i ||| (get b (i + 1) <<< 8) ||| (get b (i + 2) <<< 16) ||| (get b (i + 3) <<< 24)

/-- Decode an encoded sockaddr, e.g. the peer address returned by `prepAccept`. -/
def ofBytes? (b : ByteArray) : Option SockAddr :=
  if b.size < 2 then none else
  match b.get! 0, b.get! 1 with
  | 2, 0 => if b.size < 8 then none else some (.inet (rd32 b 4) (rd16 b 2))
  | 10, 0 =>
    if b.size < 28 then none
    else some (.inet6 (b.extract 8 24) (rd16 b 2) (rd32 b 4) (rdLe32 b 24))
  | 1, 0 =>
    let raw := b.extract 2 b.size
    -- pathname sockets are NUL-terminated; abstract names (leading NUL) are not
    let raw := if raw.size > 0 && raw.get! 0 != 0 then
        raw.extract 0 ((raw.toList.findIdx? (· == 0)).getD raw.size) else raw
    (String.fromUTF8? raw).map .unix
  | _, _ => none

end SockAddr

/-! ## Messages (`sendmsg` / `recvmsg`) -/

private def leN (b : ByteArray) (o n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc ||| ((b.get! (o + i)).toNat <<< (8 * i))) 0

private def leBytes (v n : Nat) : List UInt8 :=
  (List.range n).map fun i => (v >>> (8 * i)).toUInt8

/-- One control message (`struct cmsghdr` + data), e.g. `SCM_RIGHTS` fd passing. -/
structure Cmsg where
  level : UInt32
  type : UInt32
  data : ByteArray
  deriving Inhabited

namespace Cmsg

/-- `SCM_RIGHTS`: pass file descriptors over a Unix socket. -/
def rights (fds : Array Int32) : Cmsg :=
  { level := SockOpt.solSocket, type := 1,
    data := ⟨(fds.toList.flatMap fun fd => leBytes fd.toUInt32.toNat 4).toArray⟩ }

/-- The descriptors of an `SCM_RIGHTS` message (they are new fds in this process). -/
def fds? (c : Cmsg) : Option (Array Int32) :=
  if c.level == SockOpt.solSocket && c.type == 1 then
    some ((List.range (c.data.size / 4)).toArray.map fun i => (leN c.data (4 * i) 4).toUInt32.toInt32)
  else none

private def align8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- Encode as a control buffer (64-bit `cmsghdr` layout; the C shim asserts it).
`none` if any message's `cmsg_len` would exceed the UInt32 bound, instead of
wrapping it. -/
def encode (cs : Array Cmsg) : Option ByteArray :=
  cs.foldl (init := some .empty) fun acc c =>
    acc.bind fun buf =>
      if 16 + c.data.size > 0xFFFFFFFF then none else
        let len := 16 + c.data.size
        let hdr := leBytes len 8 ++ leBytes c.level.toNat 4 ++ leBytes c.type.toNat 4
        let pad := List.replicate (align8 len - len) (0 : UInt8)
        some (buf ++ ⟨hdr.toArray⟩ ++ c.data ++ ⟨pad.toArray⟩)

/-- Decode a control buffer as returned in `RecvMsg.control`.
All arithmetic is on `Nat`, which is arbitrary precision, so the
`off + len > b.size` bounds check cannot overflow. -/
partial def decode (b : ByteArray) : Array Cmsg := go 0 #[]
where
  go (off : Nat) (acc : Array Cmsg) : Array Cmsg :=
    if off + 16 > b.size then acc else
    let len := leN b off 8
    if len < 16 || off + len > b.size then acc else
    go (off + align8 len) (acc.push
      { level := (leN b (off + 8) 4).toUInt32, type := (leN b (off + 12) 4).toUInt32,
        data := b.extract (off + 16) (off + len) })

end Cmsg

/-- A received message, decoded from a `prepRecvMsg` / `prepRecvMsgMultishot`
completion (`RecvMsg.ofCqe?`). -/
structure RecvMsg where
  data : ByteArray
  /-- The sender's address (datagram sockets); `none` if not reported. -/
  source : Option SockAddr
  control : Array Cmsg
  /-- `MSG_*` flags, e.g. `MsgFlags.trunc`. -/
  flags : UInt32
  deriving Inhabited

/-- Decode the buffers of a successful recvmsg completion. -/
def RecvMsg.ofCqe? (c : Cqe) : Option RecvMsg :=
  if h : c.buffers.size = 4 then
    let name := c.buffers[1]
    some { data := c.buffers[0], source := if name.size == 0 then none else SockAddr.ofBytes? name,
           control := Cmsg.decode c.buffers[2], flags := (leN c.buffers[3] 0 4).toUInt32 }
  else none

/-- The two fds of a successful `prepPipe` completion: (read end, write end). -/
def Cqe.pipeFds? (c : Cqe) : Option (Int32 × Int32) :=
  match c.buffers[0]? with
  | some b => if b.size == 8 then some ((leN b 0 4).toUInt32.toInt32, (leN b 4 4).toUInt32.toInt32)
              else none
  | none => none

/-- For direct-descriptor ops (`prepOpenatDirect`, …): let the kernel pick a
free slot in the registered file table; `Cqe.res` is then the slot index. -/
def fileIndexAlloc : UInt32 := 0xFFFFFFFF

/-! ## Setup -/

/-!
Setup flags (`IORING_SETUP_*`) for `Ring.initParams`. Accepted:
* `iopoll` — busy-poll for completions (O_DIRECT I/O on polling-capable devices only).
* `sqpoll` — a kernel thread polls the SQ, so submitting needs no syscall while it
  is awake; `sqAff` pins it to `Params.sqThreadCpu`, `Params.sqThreadIdle` (ms)
  is how long it spins before sleeping.
* `cqsize` — use `Params.cqEntries` for the CQ size (default: twice the SQ);
  `clamp` clamps oversized entry counts instead of failing.
* `attachWq` — with `sqpoll`, share the SQ poll thread of the ring whose fd is
  `Params.wqFd` (which must use `sqpoll` too; otherwise setup fails, `ENXIO` on
  current kernels). Async workers are per task on modern kernels, so this is
  what attaching amounts to.
* `rDisabled` — start disabled; `Ring.enable` before submitting.
* `submitAll` — keep submitting a batch after an SQE fails to be queued.
* `coopTaskrun` — don't interrupt the task to post completions; `taskrunFlag`
  additionally lets `peekCqe` notice pending ones.
* `singleIssuer` — only the thread that created (or enabled) the ring may
  submit; others get `EEXIST`. Lean may run `IO` on any thread, so use it only
  where the ring stays on one OS thread.
* `deferTaskrun` (requires `singleIssuer`) — completions are posted only when
  the issuer waits; `peekCqe` sees them only after `Ring.getEvents` (or with
  `taskrunFlag`).
* `noSqarray` — liburing sets this itself when the kernel supports it.

Rejected with `EINVAL`: `NO_MMAP`, `REGISTERED_FD_ONLY`, `HYBRID_IOPOLL`,
`SQE128`, `CQE32` and the mixed-size variants, which need features not bound.
The kernel rejects invalid combinations (e.g. `sqpoll` with `coopTaskrun`, or
`deferTaskrun` without `singleIssuer`) with `EINVAL`.
-/
namespace SetupFlags
def iopoll       : UInt32 := 0x1
def sqpoll       : UInt32 := 0x2
def sqAff        : UInt32 := 0x4
def cqsize       : UInt32 := 0x8
def clamp        : UInt32 := 0x10
def attachWq     : UInt32 := 0x20
def rDisabled    : UInt32 := 0x40
def submitAll    : UInt32 := 0x80
def coopTaskrun  : UInt32 := 0x100
def taskrunFlag  : UInt32 := 0x200
def singleIssuer : UInt32 := 0x1000
def deferTaskrun : UInt32 := 0x2000
def noSqarray    : UInt32 := 0x10000
end SetupFlags

/-! Kernel feature bits (`IORING_FEAT_*`) reported by `Ring.features`. -/
namespace FeatureFlags
def singleMmap     : UInt32 := 0x1
def nodrop         : UInt32 := 0x2
def submitStable   : UInt32 := 0x4
def rwCurPos       : UInt32 := 0x8
def curPersonality : UInt32 := 0x10
def fastPoll       : UInt32 := 0x20
def poll32Bits     : UInt32 := 0x40
def sqpollNonfixed : UInt32 := 0x80
def extArg         : UInt32 := 0x100
def nativeWorkers  : UInt32 := 0x200
def rsrcTags       : UInt32 := 0x400
def cqeSkip        : UInt32 := 0x800
def linkedFile     : UInt32 := 0x1000
def regRegRing     : UInt32 := 0x2000
def recvsendBundle : UInt32 := 0x4000
def minTimeout     : UInt32 := 0x8000
def rwAttr         : UInt32 := 0x10000
def noIowait       : UInt32 := 0x20000
end FeatureFlags

/-- Parameters for `Ring.initParams` (the inputs of `struct io_uring_params`). -/
structure Params where
  flags : UInt32 := 0
  /-- CQ size; used with `SetupFlags.cqsize`. -/
  cqEntries : UInt32 := 0
  /-- CPU for the SQ poll thread; used with `SetupFlags.sqAff`. -/
  sqThreadCpu : UInt32 := 0
  /-- Milliseconds the SQ poll thread spins idle before sleeping; with `sqpoll`. -/
  sqThreadIdle : UInt32 := 0
  /-- Ring fd whose SQ poll thread to share (see `Ring.fd`); with `SetupFlags.attachWq`. -/
  wqFd : Int32 := 0
  deriving Repr, Inhabited

/-! ## Ring -/

private opaque RingPointed : NonemptyType

/--
An `io_uring` instance. When no longer referenced, in-flight operations are
cancelled and drained, then the ring is torn down with `io_uring_queue_exit`.
-/
def Ring : Type := RingPointed.type

instance : Nonempty Ring := RingPointed.property

namespace Ring

@[extern "lean_io_uring_queue_init_params"]
private opaque initRaw (entries flags cqEntries sqThreadCpu sqThreadIdle : UInt32) (wqFd : Int32) :
  IO Ring

/-- `io_uring_queue_init_params(entries, ring, params)`: a ring with `entries`
SQ entries (rounded up to a power of two). -/
def initParams (entries : UInt32) (p : Params) : IO Ring :=
  initRaw entries p.flags p.cqEntries p.sqThreadCpu p.sqThreadIdle p.wqFd

/-- `io_uring_queue_init(entries, ring, flags)`. -/
def init (entries : UInt32) (flags : UInt32 := 0) : IO Ring :=
  initParams entries { flags }

/-- Kernel features (`FeatureFlags`) reported at setup. -/
@[extern "lean_io_uring_features"] opaque features (ring : @& Ring) : UInt32
/-- Effective setup flags (`SetupFlags`), including any liburing added itself. -/
@[extern "lean_io_uring_setup_flags"] opaque setupFlags (ring : @& Ring) : UInt32
/-- Number of SQ entries, as sized by the kernel. -/
@[extern "lean_io_uring_sq_entries"] opaque sqEntries (ring : @& Ring) : UInt32
/-- Number of CQ entries, as sized by the kernel. -/
@[extern "lean_io_uring_cq_entries"] opaque cqEntries (ring : @& Ring) : UInt32
/-- The ring's own fd, e.g. for `Params.wqFd`. Owned by the ring: don't close it. -/
@[extern "lean_io_uring_ring_fd"] opaque fd (ring : @& Ring) : Int32

/-- `io_uring_enable_rings`: start a ring set up with `SetupFlags.rDisabled`.
Until then, submitting fails with `EBADFD` — except on `sqpoll` rings, where
submitting only publishes SQEs (no syscall) and they run once enabled. -/
@[extern "lean_io_uring_enable"]
opaque enable (ring : @& Ring) : IO Unit

/-- `io_uring_get_events`: run deferred work so pending completions are posted.
Needed before `peekCqe` on `deferTaskrun` rings (waiting does it implicitly). -/
@[extern "lean_io_uring_get_events"]
opaque getEvents (ring : @& Ring) : IO Unit

/-- Queue a no-op. -/
@[extern "lean_io_uring_prep_nop"]
opaque prepNop (ring : @& Ring) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue a read of up to `nbytes` from `fd` at `offset` (or `currentPos`).

`buf` is reused if this is its only reference and its capacity is at least
`nbytes`; otherwise a fresh buffer is allocated. The filled buffer comes back
in `Cqe.buffers`.
-/
@[extern "lean_io_uring_prep_read"]
opaque prepRead (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes : UInt32)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue a write of all of `buf` to `fd` at `offset` (or `currentPos`).
`Cqe.res` is the number of bytes written, which may be fewer than `buf.size`.
-/
@[extern "lean_io_uring_prep_write"]
opaque prepWrite (ring : @& Ring) (fd : Int32) (buf : ByteArray)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue `preadv`: buffer `i` receives up to `lens[i]` bytes, filled in order.
`bufs` and `lens` must have the same size (else `EINVAL`). Each buffer is
reused under the same rule as `prepRead`. The buffers come back in
`Cqe.buffers`, sized by how many bytes each received.
-/
@[extern "lean_io_uring_prep_readv"]
opaque prepReadv (ring : @& Ring) (fd : Int32) (bufs : Array ByteArray) (lens : @& Array UInt32)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `pwritev` of all of `bufs`, in order. -/
@[extern "lean_io_uring_prep_writev"]
opaque prepWritev (ring : @& Ring) (fd : Int32) (bufs : Array ByteArray)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `fsync(fd)`, or `fdatasync` with `FsyncFlags.datasync`. -/
@[extern "lean_io_uring_prep_fsync"]
opaque prepFsync (ring : @& Ring) (fd : Int32) (fsyncFlags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `fallocate(fd, mode, offset, len)`. -/
@[extern "lean_io_uring_prep_fallocate"]
opaque prepFallocate (ring : @& Ring) (fd : Int32) (mode : UInt32) (offset len : UInt64)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue `statx(dirfd, path, flags, mask)`. On success the completion's buffer
holds a `struct statx`; decode it with `Statx.ofBytes?`.
-/
@[extern "lean_io_uring_prep_statx"]
opaque prepStatx (ring : @& Ring) (dirfd : Int32) (path : String) (flags mask : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `openat(dirfd, path, flags, mode)`. `Cqe.res` is the new fd. -/
@[extern "lean_io_uring_prep_openat"]
opaque prepOpenat (ring : @& Ring) (dirfd : Int32) (path : String) (flags : UInt32)
  (mode : UInt32) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `close(fd)`. -/
@[extern "lean_io_uring_prep_close"]
opaque prepClose (ring : @& Ring) (fd : Int32) (userData : UInt64) (sqeFlags : UInt8 := 0) :
  IO OpId

/--
Queue a timeout of `ns` nanoseconds (or an absolute time with
`TimeoutFlags.abs`). Completes with `-ETIME` when it expires, or with `0` once
`count` other completions have been posted (`count = 0`: only on expiry).
-/
@[extern "lean_io_uring_prep_timeout"]
opaque prepTimeout (ring : @& Ring) (ns : UInt64) (count : UInt32 := 0) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue a deadline for the previous SQE, which must have been queued with
`SqeFlags.ioLink`. If it expires first, that op is cancelled (`-ECANCELED`)
and this completes with `-ETIME`; otherwise this completes with `-ECANCELED`.
-/
@[extern "lean_io_uring_prep_link_timeout"]
opaque prepLinkTimeout (ring : @& Ring) (ns : UInt64) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue removal of the timeout `target`; it completes with `-ECANCELED`.
This op completes with `0`, or `-ENOENT` if `target` is not a pending timeout. -/
@[extern "lean_io_uring_prep_timeout_remove"]
opaque prepTimeoutRemove (ring : @& Ring) (target : OpId) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue an update of the pending timeout `target` to `ns`. -/
@[extern "lean_io_uring_prep_timeout_update"]
opaque prepTimeoutUpdate (ring : @& Ring) (target : OpId) (ns : UInt64) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue cancellation of `target`. The target completes with `-ECANCELED` (its
buffers are returned as usual). This op completes with `0`, `-ENOENT` if no
such op is in flight, or `-EALREADY` if it is already running and cannot be
interrupted. With `CancelFlags.all`, `res` is the number cancelled.
-/
@[extern "lean_io_uring_prep_cancel"]
opaque prepCancel (ring : @& Ring) (target : OpId) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `socket(domain, type, protocol)`. `Cqe.res` is the new fd. -/
@[extern "lean_io_uring_prep_socket"]
opaque prepSocket (ring : @& Ring) (domain type : UInt32) (protocol : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

@[extern "lean_io_uring_prep_connect"]
private opaque prepConnectBytes (ring : @& Ring) (fd : Int32) (addr : ByteArray)
  (userData : UInt64) (sqeFlags : UInt8) : IO OpId

/-- Queue `connect(fd, addr)`. -/
def prepConnect (ring : Ring) (fd : Int32) (addr : SockAddr) (userData : UInt64)
    (sqeFlags : UInt8 := 0) : IO OpId :=
  prepConnectBytes ring fd addr.toBytes userData sqeFlags

@[extern "lean_io_uring_prep_bind"]
private opaque prepBindBytes (ring : @& Ring) (fd : Int32) (addr : ByteArray)
  (userData : UInt64) (sqeFlags : UInt8) : IO OpId

/-- Queue `bind(fd, addr)`. Linux 6.11+ (`Opcode.bind`). -/
def prepBind (ring : Ring) (fd : Int32) (addr : SockAddr) (userData : UInt64)
    (sqeFlags : UInt8 := 0) : IO OpId :=
  prepBindBytes ring fd addr.toBytes userData sqeFlags

/-- Queue `listen(fd, backlog)`. Linux 6.11+ (`Opcode.listen`). -/
@[extern "lean_io_uring_prep_listen"]
opaque prepListen (ring : @& Ring) (fd : Int32) (backlog : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue `accept4(fd, …, flags)` (`flags`: `SockType.nonblock`/`cloexec`).
`Cqe.res` is the connection's fd. With `wantPeer`, the completion's buffer
holds the peer's address; decode it with `SockAddr.ofBytes?`.
-/
@[extern "lean_io_uring_prep_accept"]
opaque prepAccept (ring : @& Ring) (fd : Int32) (flags : UInt32 := 0) (wantPeer : Bool := false)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/--
Queue a multishot accept: one completion per connection (`res` = its fd),
flagged `CqeFlags.more` while the op stays armed. It ends with a completion
without `more` — on error, or after `prepCancel`.
-/
@[extern "lean_io_uring_prep_multishot_accept"]
opaque prepMultishotAccept (ring : @& Ring) (fd : Int32) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `send(fd, buf, flags)`. `Cqe.res` is the number of bytes sent. -/
@[extern "lean_io_uring_prep_send"]
opaque prepSend (ring : @& Ring) (fd : Int32) (buf : ByteArray) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `recv(fd, …, nbytes, flags)`; buffer handling as for `prepRead`.
`res = 0` means the peer closed its end. -/
@[extern "lean_io_uring_prep_recv"]
opaque prepRecv (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes : UInt32)
  (flags : UInt32 := 0) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `shutdown(fd, how)` (`ShutdownHow`). -/
@[extern "lean_io_uring_prep_shutdown"]
opaque prepShutdown (ring : @& Ring) (fd : Int32) (how : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-! ### Registered files

A ring can hold a table of registered files. Ops address them by slot index
with `SqeFlags.fixedFile`, avoiding per-op file lookups. "Direct" ops create
descriptors straight into a slot (no regular fd). The kernel validates slot
indices (`-EBADF` for an empty or out-of-range slot). -/

/-- `io_uring_register_files`: register `fds` as slots `0 … fds.size - 1`.
The ring holds its own references: closing the original fds is fine. -/
@[extern "lean_io_uring_register_files"]
opaque registerFiles (ring : @& Ring) (fds : @& Array Int32) : IO Unit

/-- `io_uring_register_files_sparse`: register `n` empty slots. -/
@[extern "lean_io_uring_register_files_sparse"]
opaque registerFilesSparse (ring : @& Ring) (n : UInt32) : IO Unit

/-- `io_uring_register_files_update`: replace slots `off …` with `fds`
(`-1` clears a slot). Returns the number of slots updated. -/
@[extern "lean_io_uring_update_files"]
opaque updateFiles (ring : @& Ring) (off : UInt32) (fds : @& Array Int32) : IO UInt32

/-- `io_uring_unregister_files`: drop the whole file table. -/
@[extern "lean_io_uring_unregister_files"]
opaque unregisterFiles (ring : @& Ring) : IO Unit

/-- Queue `openat` into registered-file slot `fileIndex` (or `fileIndexAlloc`). -/
@[extern "lean_io_uring_prep_openat_direct"]
opaque prepOpenatDirect (ring : @& Ring) (dirfd : Int32) (path : String) (flags mode : UInt32)
  (fileIndex : UInt32) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `socket` into registered-file slot `fileIndex` (or `fileIndexAlloc`). -/
@[extern "lean_io_uring_prep_socket_direct"]
opaque prepSocketDirect (ring : @& Ring) (domain type protocol : UInt32) (fileIndex : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `accept` of a connection into registered-file slot `fileIndex`
(or `fileIndexAlloc`). `fd` is the listening socket (a slot with `fixedFile`). -/
@[extern "lean_io_uring_prep_accept_direct"]
opaque prepAcceptDirect (ring : @& Ring) (fd : Int32) (flags : UInt32) (fileIndex : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue closing registered-file slot `fileIndex`. -/
@[extern "lean_io_uring_prep_close_direct"]
opaque prepCloseDirect (ring : @& Ring) (fileIndex : UInt32) (userData : UInt64)
  (sqeFlags : UInt8 := 0) : IO OpId

/-! ### Registered (fixed) buffers

`registerBuffers count size` allocates `count` buffers of `size` bytes that
the *ring owns* and registers them with the kernel, which pins them so fixed
ops skip per-op page mapping. The kernel may write into a buffer whenever a
fixed read on it is in flight, so Lean code never holds this memory directly:
data moves in and out with `fixedBufferWrite` / `fixedBufferRead` (copies).
Every index/offset/length is bounds-checked (`EINVAL`), and the buffers
cannot be unregistered while a fixed op is queued (`EBUSY`). -/

/-- Allocate and register `count` ring-owned buffers of `size` bytes each.
One set per ring (`EBUSY` if already registered). -/
@[extern "lean_io_uring_register_buffers"]
opaque registerBuffers (ring : @& Ring) (count size : UInt32) : IO Unit

/-- Unregister and free the fixed buffers (`EBUSY` while fixed ops are queued). -/
@[extern "lean_io_uring_unregister_buffers"]
opaque unregisterBuffers (ring : @& Ring) : IO Unit

/-- Copy `len` bytes at `off` out of fixed buffer `idx`. -/
@[extern "lean_io_uring_fixed_buffer_read"]
opaque fixedBufferRead (ring : @& Ring) (idx off len : UInt32) : IO ByteArray

/-- Copy `data` into fixed buffer `idx` at `off`. -/
@[extern "lean_io_uring_fixed_buffer_write"]
opaque fixedBufferWrite (ring : @& Ring) (idx off : UInt32) (data : @& ByteArray) : IO Unit

/-- Queue a read of `len` bytes from `fd` at `offset` into fixed buffer
`bufIndex` at `bufOffset`. Read the data with `fixedBufferRead`. -/
@[extern "lean_io_uring_prep_read_fixed"]
opaque prepReadFixed (ring : @& Ring) (fd : Int32) (bufIndex bufOffset len : UInt32)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue a write of `len` bytes from fixed buffer `bufIndex` at `bufOffset`
to `fd` at `offset`. -/
@[extern "lean_io_uring_prep_write_fixed"]
opaque prepWriteFixed (ring : @& Ring) (fd : Int32) (bufIndex bufOffset len : UInt32)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-! ### Provided buffer rings

A buffer group `bgid` is a ring-owned pool of `count` buffers of `size`
bytes that the kernel picks from when data actually arrives, so idle reads
hold no memory and one multishot `recv` can deliver many messages.
Completions of `*Select` ops carry `CqeFlags.buffer`; the shim copies the
data into `Cqe.buffers` and immediately returns the buffer to the pool. An op
finding the pool empty fails with `-ENOBUFS` (a multishot op then stops).
A group cannot be freed while ops select from it (`EBUSY`). -/

/-- Create buffer group `bgid` with `count` (a power of two, ≤ 32768)
ring-owned buffers of `size` bytes. -/
@[extern "lean_io_uring_setup_buf_ring"]
opaque setupBufRing (ring : @& Ring) (bgid : UInt16) (count size : UInt32) : IO Unit

/-- Free buffer group `bgid` (`ENOENT` if none, `EBUSY` while ops select from it). -/
@[extern "lean_io_uring_free_buf_ring"]
opaque freeBufRing (ring : @& Ring) (bgid : UInt16) : IO Unit

/-- Queue a read of up to `nbytes` (0: a whole buffer) from `fd` at `offset`
into a buffer picked from group `bgid`. -/
@[extern "lean_io_uring_prep_read_select"]
opaque prepReadSelect (ring : @& Ring) (fd : Int32) (bgid : UInt16) (nbytes : UInt32)
  (offset : UInt64) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue a `recv` into a buffer picked from group `bgid`. -/
@[extern "lean_io_uring_prep_recv_select"]
opaque prepRecvSelect (ring : @& Ring) (fd : Int32) (bgid : UInt16) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue a multishot `recv`: one completion per chunk received, each with
its data copied out of a buffer from group `bgid`, flagged `CqeFlags.more`
while armed. Ends on EOF (`res = 0`), error, an empty pool, or `prepCancel`. -/
@[extern "lean_io_uring_prep_recv_multishot"]
opaque prepRecvMultishot (ring : @& Ring) (fd : Int32) (bgid : UInt16) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-! ### Polling -/

/-- Queue a one-shot poll for `mask` (`PollMask`) on `fd`; `res` is the ready events. -/
@[extern "lean_io_uring_prep_poll_add"]
opaque prepPollAdd (ring : @& Ring) (fd : Int32) (mask : UInt32) (userData : UInt64)
  (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue a multishot poll: a completion (flagged `CqeFlags.more`) each time `fd`
becomes ready, until removed, cancelled or an error. -/
@[extern "lean_io_uring_prep_poll_multishot"]
opaque prepPollMultishot (ring : @& Ring) (fd : Int32) (mask : UInt32) (userData : UInt64)
  (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue removal of poll `target`; it completes with `-ECANCELED`. -/
@[extern "lean_io_uring_prep_poll_remove"]
opaque prepPollRemove (ring : @& Ring) (target : OpId) (userData : UInt64)
  (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue a change of poll `target`'s event mask (`flags`: `PollFlags`). Its
`OpId` stays the same. -/
@[extern "lean_io_uring_prep_poll_update"]
opaque prepPollUpdate (ring : @& Ring) (target : OpId) (mask : UInt32) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-! ### Datagrams and messages -/

@[extern "lean_io_uring_prep_sendto"]
private opaque prepSendToBytes (ring : @& Ring) (fd : Int32) (buf addr : ByteArray) (flags : UInt32)
  (userData : UInt64) (sqeFlags : UInt8) : IO OpId

/-- Queue `sendto(fd, buf, flags, addr)`; the buffer comes back in `Cqe.buffers`. -/
def prepSendTo (ring : Ring) (fd : Int32) (buf : ByteArray) (addr : SockAddr)
    (flags : UInt32 := 0) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId :=
  prepSendToBytes ring fd buf addr.toBytes flags userData sqeFlags

@[extern "lean_io_uring_prep_sendmsg"]
private opaque prepSendMsgBytes (ring : @& Ring) (fd : Int32) (buf addr control : ByteArray)
  (flags : UInt32) (userData : UInt64) (sqeFlags : UInt8) : IO OpId

/-- Queue `sendmsg`: `buf` to `dest` (if given) with control messages (e.g.
`Cmsg.rights` to pass fds). The buffer comes back in `Cqe.buffers`. -/
def prepSendMsg (ring : Ring) (fd : Int32) (buf : ByteArray) (dest : Option SockAddr := none)
    (control : Array Cmsg := #[]) (flags : UInt32 := 0) (userData : UInt64)
    (sqeFlags : UInt8 := 0) : IO OpId := do
  let some cbuf := Cmsg.encode control
    | throw <| IO.userError "prepSendMsg: control message too large for cmsg_len"
  prepSendMsgBytes ring fd buf (dest.map (·.toBytes) |>.getD .empty) cbuf flags userData sqeFlags

/-- Queue `recvmsg` of up to `nbytes` (and up to `controlLen` bytes of control
data). Decode the completion with `RecvMsg.ofCqe?`; `buf` is reused as in `prepRead`. -/
@[extern "lean_io_uring_prep_recvmsg"]
opaque prepRecvMsg (ring : @& Ring) (fd : Int32) (buf : ByteArray) (nbytes : UInt32)
  (controlLen : UInt32 := 0) (flags : UInt32 := 0) (userData : UInt64)
  (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue a multishot `recvmsg` from buffer group `bgid`: one completion per
message, each decodable with `RecvMsg.ofCqe?`. Each group buffer must hold a
16-byte header, a 128-byte address, `controlLen` and the payload. -/
@[extern "lean_io_uring_prep_recvmsg_multishot"]
opaque prepRecvMsgMultishot (ring : @& Ring) (fd : Int32) (bgid : UInt16) (controlLen : UInt32 := 0)
  (flags : UInt32 := 0) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-! ### Socket options (Linux 6.7+; see `Sys` for blocking fallbacks) -/

/-- Queue `setsockopt(fd, level, optname, value)` (`SockOpt`). -/
@[extern "lean_io_uring_prep_setsockopt"]
opaque prepSetsockopt (ring : @& Ring) (fd : Int32) (level optname : UInt32) (value : ByteArray)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `getsockopt` with a `len`-byte buffer; the value comes back as the
buffer. The kernel only supports level `SockOpt.solSocket` here (other levels
fail with `-EOPNOTSUPP`); use `Sys.getsockopt` for those. -/
@[extern "lean_io_uring_prep_getsockopt"]
opaque prepGetsockopt (ring : @& Ring) (fd : Int32) (level optname len : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-! ### Filesystem -/

/-- Queue `mkdirat(dirfd, path, mode)`. -/
@[extern "lean_io_uring_prep_mkdirat"]
opaque prepMkdirat (ring : @& Ring) (dirfd : Int32) (path : String) (mode : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `unlinkat(dirfd, path, flags)`; `AtFlags.removedir` removes a directory. -/
@[extern "lean_io_uring_prep_unlinkat"]
opaque prepUnlinkat (ring : @& Ring) (dirfd : Int32) (path : String) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `renameat2(olddirfd, oldpath, newdirfd, newpath, flags)` (`RenameFlags`). -/
@[extern "lean_io_uring_prep_renameat"]
opaque prepRenameat (ring : @& Ring) (olddirfd : Int32) (oldpath : String) (newdirfd : Int32)
  (newpath : String) (flags : UInt32 := 0) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `linkat(olddirfd, oldpath, newdirfd, newpath, flags)`. -/
@[extern "lean_io_uring_prep_linkat"]
opaque prepLinkat (ring : @& Ring) (olddirfd : Int32) (oldpath : String) (newdirfd : Int32)
  (newpath : String) (flags : UInt32 := 0) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `symlinkat(target, newdirfd, linkpath)`. -/
@[extern "lean_io_uring_prep_symlinkat"]
opaque prepSymlinkat (ring : @& Ring) (target : String) (newdirfd : Int32) (linkpath : String)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

@[extern "lean_io_uring_prep_openat2"]
private opaque prepOpenat2Raw (ring : @& Ring) (dirfd : Int32) (path : String) (flags mode resolve : UInt64)
  (userData : UInt64) (sqeFlags : UInt8) : IO OpId

/-- Queue `openat2(dirfd, path, how)`. `Cqe.res` is the new fd. -/
def prepOpenat2 (ring : Ring) (dirfd : Int32) (path : String) (how : OpenHow)
    (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId :=
  prepOpenat2Raw ring dirfd path how.flags how.mode how.resolve userData sqeFlags

/-- Queue `ftruncate(fd, len)`. Linux 6.9+ (`Opcode.ftruncate`). -/
@[extern "lean_io_uring_prep_ftruncate"]
opaque prepFtruncate (ring : @& Ring) (fd : Int32) (len : UInt64) (userData : UInt64)
  (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `posix_fadvise(fd, offset, len, advice)` (`FadviseAdvice`). -/
@[extern "lean_io_uring_prep_fadvise"]
opaque prepFadvise (ring : @& Ring) (fd : Int32) (offset len : UInt64) (advice : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `sync_file_range(fd, offset, len, flags)` (`SyncFileRangeFlags`). -/
@[extern "lean_io_uring_prep_sync_file_range"]
opaque prepSyncFileRange (ring : @& Ring) (fd : Int32) (offset : UInt64) (len flags : UInt32)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `pipe2(flags)`; decode the fds with `Cqe.pipeFds?`. Recent kernels (`Opcode.pipe`). -/
@[extern "lean_io_uring_prep_pipe"]
opaque prepPipe (ring : @& Ring) (flags : UInt32 := 0) (userData : UInt64)
  (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `splice(fdIn, offIn, fdOut, offOut, nbytes, flags)`; an offset of `-1`
uses (and advances) the file position, and must be `-1` for a pipe. -/
@[extern "lean_io_uring_prep_splice"]
opaque prepSplice (ring : @& Ring) (fdIn : Int32) (offIn : Int64) (fdOut : Int32) (offOut : Int64)
  (nbytes : UInt32) (flags : UInt32 := 0) (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue `tee(fdIn, fdOut, nbytes, flags)`: duplicate pipe data without consuming it. -/
@[extern "lean_io_uring_prep_tee"]
opaque prepTee (ring : @& Ring) (fdIn fdOut : Int32) (nbytes : UInt32) (flags : UInt32 := 0)
  (userData : UInt64) (sqeFlags : UInt8 := 0) : IO OpId

/-- Queue cancellation of ops on `fd` (all of them with `CancelFlags.all`, then
`res` is the count). -/
@[extern "lean_io_uring_prep_cancel_fd"]
opaque prepCancelFd (ring : @& Ring) (fd : Int32) (flags : UInt32 := 0) (userData : UInt64)
  (sqeFlags : UInt8 := 0) : IO OpId

/-! ### Notification and batching -/

/-- Note: io_uring waits for readiness even on `O_NONBLOCK` descriptors such as a
non-blocking eventfd, so a ring read of an unsignalled eventfd blocks rather
than failing with `-EAGAIN`.

`io_uring_register_eventfd`: the kernel signals `fd` (an eventfd, see
`Sys.eventfd`) whenever a completion is posted — for integrating the ring
into another event loop. With `async`, only for completions of ops that
didn't complete inline. -/
@[extern "lean_io_uring_register_eventfd"]
opaque registerEventfd (ring : @& Ring) (fd : Int32) (async : Bool := false) : IO Unit

@[extern "lean_io_uring_unregister_eventfd"]
opaque unregisterEventfd (ring : @& Ring) : IO Unit

/-- Wait until at least `waitNr` completions are ready (giving up after
`timeoutNs`; 0 = never), then consume up to `max` of them in one call.
`waitNr = 0` doesn't wait.

NOTE: with `waitNr > 0` this blocks the calling OS thread; see `waitCqe`. -/
@[extern "lean_io_uring_wait_batch"]
opaque waitBatch (ring : @& Ring) (waitNr max : UInt32) (timeoutNs : UInt64 := 0) : IO (Array Cqe)

/-- Consume up to `max` ready completions without waiting. -/
def peekBatch (ring : Ring) (max : UInt32) : IO (Array Cqe) := ring.waitBatch 0 max

/-- Whether the running kernel supports `opcode` (`Opcode.*`). -/
@[extern "lean_io_uring_op_supported"]
opaque opSupported (ring : @& Ring) (opcode : UInt8) : IO Bool

/-- `io_uring_submit`: returns the number of SQEs submitted. -/
@[extern "lean_io_uring_submit"]
opaque submit (ring : @& Ring) : IO UInt32

/-- `io_uring_queue_exit`: drain outstanding ops, unmap the rings, and close
the ring fd. Afterwards the ring must not be used again: every other ring
operation then fails with `EBADF` instead of touching unmapped memory or a
reused fd. The finalizer skips teardown for an already-closed ring. Fails
with `EBUSY` if outstanding ops could not be drained (ring left untouched). -/
@[extern "lean_io_uring_queue_exit"]
opaque close (ring : @& Ring) : IO Unit

/-- `io_uring_submit_and_wait`: submit, then wait for at least `waitNr` completions.

NOTE: like `waitCqe`, this blocks the OS thread. Lean's IO runtime has a fixed
worker pool, so don't block all workers on rings — run such waits on a
dedicated thread or prefer non-blocking `peekCqe`/`peekBatch`. -/
@[extern "lean_io_uring_submit_and_wait"]
opaque submitAndWait (ring : @& Ring) (waitNr : UInt32) : IO UInt32

/-- Block until a completion is available, then consume it.

NOTE: blocks the calling OS thread. Lean runs IO on a fixed-size worker pool,
so blocking every worker on `waitCqe` deadlocks the runtime — run blocking
waits on a dedicated thread, or drive the ring with non-blocking `peekCqe`. -/
@[extern "lean_io_uring_wait_cqe"]
opaque waitCqe (ring : @& Ring) : IO Cqe

/-- Wait at most `ns` nanoseconds for a completion; `none` on timeout.

NOTE: blocks the calling OS thread (up to `ns`); see `waitCqe`. -/
@[extern "lean_io_uring_wait_cqe_timeout"]
opaque waitCqeTimeout (ring : @& Ring) (ns : UInt64) : IO (Option Cqe)

/-- Consume a completion if one is available, without blocking. -/
@[extern "lean_io_uring_peek_cqe"]
opaque peekCqe (ring : @& Ring) : IO (Option Cqe)

/-- Number of operations queued but not yet reaped. -/
@[extern "lean_io_uring_inflight"]
opaque inflight (ring : @& Ring) : IO USize

/-- Submit and return the next completion. Only for one-op-at-a-time use:
if other ops are in flight, the completion returned may belong to one of them. -/
def run1 (ring : Ring) : IO Cqe := do
  discard <| ring.submitAndWait 1
  ring.waitCqe

end Ring

/-! ## Plain syscalls

Blocking helpers outside the ring, for what io_uring cannot do or only does on
newer kernels. -/
namespace Sys

/-- `setsockopt(fd, level, optname, value)` (`SockOpt`). -/
@[extern "lean_io_uring_sys_setsockopt"]
opaque setsockopt (fd : Int32) (level optname : UInt32) (value : @& ByteArray) : IO Unit

/-- `getsockopt` with a `len`-byte buffer. -/
@[extern "lean_io_uring_sys_getsockopt"]
opaque getsockopt (fd : Int32) (level optname len : UInt32) : IO ByteArray

@[extern "lean_io_uring_sys_getsockname"] private opaque getsocknameBytes (fd : Int32) : IO ByteArray
@[extern "lean_io_uring_sys_getpeername"] private opaque getpeernameBytes (fd : Int32) : IO ByteArray

/-- The socket's local address, e.g. the port picked after binding port 0. -/
def getsockname (fd : Int32) : IO SockAddr := do
  let some a := SockAddr.ofBytes? (← getsocknameBytes fd)
    | throw <| IO.userError "getsockname: unsupported address family"
  return a

/-- The connected peer's address. -/
def getpeername (fd : Int32) : IO SockAddr := do
  let some a := SockAddr.ofBytes? (← getpeernameBytes fd)
    | throw <| IO.userError "getpeername: unsupported address family"
  return a

/-- `eventfd(initval, flags)` (flags: `OpenFlags.cloexec` / `nonblock`, or 1 for semaphore mode). -/
@[extern "lean_io_uring_sys_eventfd"]
opaque eventfd (initval : UInt32 := 0) (flags : UInt32 := 0) : IO Int32

end Sys

end IoUring.Raw
