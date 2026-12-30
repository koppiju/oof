//! The memory of an interpreted program: allocations of bytes, addressed by 64-bit addresses that carry their
//! allocation.
//!
//! An address is `(allocation id << 32) | offset`, so an integer that came from a pointer keeps its provenance, and
//! pointer arithmetic on it is plain integer arithmetic. Address 0 is null; the ids start at 1, so no valid address
//! lies below 2^32 (small integers such as the formatter's sink markers are never mistaken for one). Every access
//! names its size and is checked against the bounds and the liveness of its allocation: an access outside of it,
//! into a freed one or into no allocation at all is a [`Fault`], which the interpreter reports as undefined
//! behaviour instead of corrupting memory as a native build would.
//!
//! Every task has a stack of its own, one allocation that grows and shrinks with its frames (the main task's is
//! [`Memory::STACK`]), like a native stack: an address into a frame that has returned is not detected (no liveness
//! is kept per frame).
//! Freed heap allocations keep their id, so a later access through a dangling address is a fault, never an access to
//! a newer object.
//!
//! For the audit of the link counts the memory also keeps their shadow ([`LinkShadow`], if the run audits): its own
//! operations tell the shadow which bytes were overwritten, copied or freed, so that no write is missed.

use super::shadow::LinkShadow;
use crate::datastructures::types::def::DefId;

/// An address in the interpreter's memory (see the module documentation for its encoding).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Addr(pub u64);

impl Addr {
    pub const NULL: Addr = Addr(0);

    /// The address `offset` bytes into the allocation `id`.
    pub fn new(id: u32, offset: u64) -> Addr {
        Addr((u64::from(id) << 32) | offset)
    }

    /// The allocation the address points into (0 for null and for integers that never were addresses).
    pub fn alloc(self) -> u32 {
        (self.0 >> 32) as u32
    }

    /// The offset of the address in its allocation.
    pub fn offset(self) -> u64 {
        self.0 & 0xffff_ffff
    }

    /// The address `n` bytes further (wrapping, as C pointer arithmetic on a corrupt pointer would).
    pub fn offset_by(self, n: u64) -> Addr {
        Addr(self.0.wrapping_add(n))
    }

    pub fn is_null(self) -> bool {
        self.0 == 0
    }

    /// Whether the address lies in the first page of the address space, where no system places an object: null, and
    /// small numbers that stand for something else (the sinks of the console).
    pub fn is_in_null_page(self) -> bool {
        self.0 < 4096
    }
}

/// What an allocation holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocKind {
    /// the frames of the interpreter's stack
    Stack,
    /// an object of the heap (`new`, the element storage of a growable array, a text buffer of the runtime)
    Heap,
    /// a global variable
    Global,
    /// a string literal (read-only)
    Literal,
    /// a function: its address is a function pointer, it has no bytes
    Function(DefId),
}

/// One allocation: its bytes and whether it is still alive.
#[derive(Debug)]
struct Alloc {
    bytes: Vec<u8>,
    kind: AllocKind,
    live: bool,
}

/// An access the memory refuses: what was accessed and why it is invalid.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fault(pub String);

pub type MemResult<T> = Result<T, Fault>;

/// The largest allocation the interpreter makes (offsets are 32 bits).
pub const MAX_ALLOC: u64 = 0xffff_ffff;

/// All allocations of a program run.
#[derive(Debug)]
pub struct Memory {
    allocs: Vec<Alloc>,
    /// the bytes of the live heap allocations, for the memory limit
    heap_bytes: u64,
    /// the stack of the running task
    stack: u32,
    /// the shadow of the link counts, if the run audits them
    links: Option<Box<LinkShadow>>,
}

impl Default for Memory {
    fn default() -> Self {
        Memory::new()
    }
}

impl Memory {
    /// The id of the stack allocation of the main task.
    pub const STACK: u32 = 1;

    /// Memory with the (empty) stack allocation and nothing else.
    pub fn new() -> Memory {
        let null = Alloc { bytes: Vec::new(), kind: AllocKind::Literal, live: false };
        let stack = Alloc { bytes: Vec::new(), kind: AllocKind::Stack, live: true };
        Memory { allocs: vec![null, stack], heap_bytes: 0, stack: Memory::STACK, links: None }
    }

    /// Starts keeping the shadow of the link counts (before the program stores its first link).
    pub(crate) fn audit_links(&mut self) {
        self.links = Some(Box::default());
    }

    /// The shadow of the link counts, if the run audits them.
    #[inline]
    pub(crate) fn links(&mut self) -> Option<&mut LinkShadow> {
        self.links.as_deref_mut()
    }

    /// The `len` bytes at `addr` hold no live link any more: they are overwritten, or their value was moved out or
    /// released.
    #[inline]
    pub(crate) fn forget_links(&mut self, addr: Addr, len: u64) {
        if let Some(links) = &mut self.links {
            links.forget(addr, len);
        }
    }

    /// A new zeroed allocation of `size` bytes holding `kind`.
    pub fn alloc(&mut self, kind: AllocKind, size: u64) -> MemResult<Addr> {
        if size > MAX_ALLOC {
            return Err(Fault(format!("an allocation of {size} bytes is larger than the interpreter supports")));
        }
        if kind == AllocKind::Heap {
            self.heap_bytes += size;
        }
        let id = u32::try_from(self.allocs.len()).map_err(|_| Fault("too many allocations".into()))?;
        self.allocs.push(Alloc { bytes: vec![0; size as usize], kind, live: true });
        Ok(Addr::new(id, 0))
    }

    /// A new read-only allocation holding `bytes` (a string literal, static data of the runtime).
    pub fn alloc_literal(&mut self, bytes: &[u8]) -> MemResult<Addr> {
        let addr = self.alloc(AllocKind::Literal, 0)?;
        self.allocs[addr.alloc() as usize].bytes = bytes.to_vec();
        Ok(addr)
    }

    /// Frees the heap allocation `addr` points to the start of.
    pub fn free(&mut self, addr: Addr) -> MemResult<()> {
        let a = self.allocation(addr)?;
        if a.kind != AllocKind::Heap || addr.offset() != 0 {
            return Err(Fault(format!("free of {} which is not the start of a heap object", describe(addr))));
        }
        let size = a.bytes.len() as u64;
        let a = &mut self.allocs[addr.alloc() as usize];
        a.live = false;
        a.bytes = Vec::new();
        self.heap_bytes -= size;
        if let Some(links) = &mut self.links {
            links.forget_alloc(addr.alloc());
        }
        Ok(())
    }

    /// The bytes of the live heap allocations.
    pub fn heap_bytes(&self) -> u64 {
        self.heap_bytes
    }

    /// Whether `addr` points into an allocation that was freed (a heap object, or the stack of a task that ended).
    pub(crate) fn is_freed(&self, addr: Addr) -> bool {
        addr.alloc() != 0 && self.allocs.get(addr.alloc() as usize).is_some_and(|a| !a.live)
    }

    /// What the allocation of `addr` holds, if it is live.
    pub fn kind(&self, addr: Addr) -> Option<AllocKind> {
        self.allocs.get(addr.alloc() as usize).filter(|a| a.live).map(|a| a.kind)
    }

    /// The size of the live allocation `addr` points into.
    pub fn size_of(&self, addr: Addr) -> MemResult<u64> {
        Ok(self.allocation(addr)?.bytes.len() as u64)
    }

    fn allocation(&self, addr: Addr) -> MemResult<&Alloc> {
        match self.allocs.get(addr.alloc() as usize) {
            Some(a) if a.live => Ok(a),
            Some(_) if addr.alloc() != 0 => Err(Fault(format!("access to {} after it was freed", describe(addr)))),
            _ => Err(Fault(format!("access through {}, which points to no object", describe(addr)))),
        }
    }

    /// The range of `len` bytes at `addr` in its allocation, checked.
    fn range(&self, addr: Addr, len: u64) -> MemResult<(usize, std::ops::Range<usize>)> {
        let a = self.allocation(addr)?;
        let start = addr.offset();
        let end = start.checked_add(len).filter(|e| *e <= a.bytes.len() as u64).ok_or_else(|| {
            Fault(format!("access of {len} bytes at {} outside of its object of {} bytes", describe(addr), a.bytes.len()))
        })?;
        Ok((addr.alloc() as usize, start as usize..end as usize))
    }

    /// The `len` bytes at `addr`.
    pub fn read(&self, addr: Addr, len: u64) -> MemResult<&[u8]> {
        if len == 0 {
            return Ok(&[]);
        }
        let (id, r) = self.range(addr, len)?;
        Ok(&self.allocs[id].bytes[r])
    }

    /// The `len` bytes at `addr`, writable. Literals are read-only.
    pub fn write_slice(&mut self, addr: Addr, len: u64) -> MemResult<&mut [u8]> {
        if len == 0 {
            return Ok(&mut []);
        }
        let (id, r) = self.range(addr, len)?;
        if self.allocs[id].kind == AllocKind::Literal {
            return Err(Fault(format!("write to the string literal at {}", describe(addr))));
        }
        self.forget_links(addr, len);
        Ok(&mut self.allocs[id].bytes[r])
    }

    /// Writes `bytes` at `addr`.
    pub fn write(&mut self, addr: Addr, bytes: &[u8]) -> MemResult<()> {
        self.write_slice(addr, bytes.len() as u64)?.copy_from_slice(bytes);
        Ok(())
    }

    /// Fills `len` bytes at `addr` with zeros.
    pub fn zero(&mut self, addr: Addr, len: u64) -> MemResult<()> {
        self.write_slice(addr, len)?.fill(0);
        Ok(())
    }

    /// Copies `len` bytes from `src` to `dst` (the ranges may overlap). For the audit of the link counts, the links
    /// in the bytes go to the destination ([`LinkShadow::relocate`]).
    pub fn copy(&mut self, dst: Addr, src: Addr, len: u64) -> MemResult<()> {
        if len == 0 {
            return Ok(());
        }
        // the shadow is told once, of the copy as a whole: not of the write of the destination
        let links = self.links.take();
        let copied = self.copy_bytes(dst, src, len);
        self.links = links;
        if let (Ok(()), Some(links)) = (&copied, &mut self.links) {
            links.relocate(dst, src, len);
        }
        copied
    }

    /// Copies the bytes of [`Memory::copy`].
    fn copy_bytes(&mut self, dst: Addr, src: Addr, len: u64) -> MemResult<()> {
        if dst.alloc() == src.alloc() {
            self.range(src, len)?;
            self.write_slice(dst, len)?;
            let bytes = &mut self.allocs[dst.alloc() as usize].bytes;
            bytes.copy_within(src.offset() as usize..(src.offset() + len) as usize, dst.offset() as usize);
            return Ok(());
        }
        let data = self.read(src, len)?.to_vec();
        self.write(dst, &data)
    }

    /// The `len` bytes at `addr` if the access is valid (the fast path of the scalar accesses; the checked
    /// accessors say what is wrong with an invalid one).
    #[inline]
    fn valid(&self, addr: Addr, len: u64) -> Option<&Alloc> {
        let a = self.allocs.get(addr.alloc() as usize)?;
        (a.live && addr.offset() + len <= a.bytes.len() as u64).then_some(a)
    }

    /// The unsigned integer of `len` (1, 2, 4 or 8) little-endian bytes at `addr`.
    #[inline]
    pub fn read_uint(&self, addr: Addr, len: u64) -> MemResult<u64> {
        match self.valid(addr, len) {
            Some(a) => Ok(load(&a.bytes, addr.offset() as usize, len)),
            None => self.read(addr, len).map(|bytes| load(bytes, 0, len)),
        }
    }

    /// Writes the low `len` (1, 2, 4 or 8) bytes of `v` at `addr`, little-endian.
    #[inline]
    pub fn write_uint(&mut self, addr: Addr, len: u64, v: u64) -> MemResult<()> {
        if self.valid(addr, len).is_some_and(|a| a.kind != AllocKind::Literal) {
            self.forget_links(addr, len);
            store(&mut self.allocs[addr.alloc() as usize].bytes, addr.offset() as usize, len, v);
            return Ok(());
        }
        self.write(addr, &v.to_le_bytes()[..len as usize])
    }

    /// The address stored at `addr`.
    pub fn read_addr(&self, addr: Addr) -> MemResult<Addr> {
        self.read_uint(addr, 8).map(Addr)
    }

    /// The function a function pointer points to.
    pub fn function(&self, addr: Addr) -> MemResult<DefId> {
        match self.allocs.get(addr.alloc() as usize) {
            Some(Alloc { kind: AllocKind::Function(def), .. }) if addr.offset() == 0 => Ok(*def),
            _ => Err(Fault(format!("call through {}, which is no function", describe(addr)))),
        }
    }

    /// The id of the stack of the running task.
    pub fn stack(&self) -> u32 {
        self.stack
    }

    /// Makes the stack `id` the stack of the running task.
    pub fn set_stack(&mut self, id: u32) {
        self.stack = id;
    }

    /// A new, empty stack (for a task).
    pub fn new_stack(&mut self) -> u32 {
        self.allocs.push(Alloc { bytes: Vec::new(), kind: AllocKind::Stack, live: true });
        (self.allocs.len() - 1) as u32
    }

    /// Ends the stack `id` of a task that finished.
    pub fn free_stack(&mut self, id: u32) {
        let a = &mut self.allocs[id as usize];
        a.bytes = Vec::new();
        a.live = false;
        if let Some(links) = &mut self.links {
            links.forget_alloc(id);
        }
    }

    /// The unsigned integer of `len` (1, 2, 4 or 8) bytes at `offset` of the running task's stack, which holds
    /// them (a scalar local of a frame).
    #[inline]
    pub fn stack_uint(&self, offset: u64, len: u64) -> u64 {
        load(&self.allocs[self.stack as usize].bytes, offset as usize, len)
    }

    /// Writes the low `len` (1, 2, 4 or 8) bytes of `v` at `offset` of the running task's stack, which holds them.
    /// The shadow of the link counts is not told: the fast path that writes this way never writes a local that can
    /// hold a counted link while the run audits (`fast::decode_body`).
    #[inline]
    pub fn set_stack_uint(&mut self, offset: u64, len: u64, v: u64) {
        store(&mut self.allocs[self.stack as usize].bytes, offset as usize, len, v);
    }

    /// The bytes of the running task's stack (frames grow it, returns shrink it).
    pub fn stack_len(&self) -> u64 {
        self.allocs[self.stack as usize].bytes.len() as u64
    }

    /// Grows or shrinks the running task's stack to `len` bytes; new bytes are zero.
    pub fn resize_stack(&mut self, len: u64) {
        if len < self.stack_len() {
            self.forget_links(Addr::new(self.stack, len), self.stack_len() - len);
        }
        self.allocs[self.stack as usize].bytes.resize(len as usize, 0);
    }
}

/// The address as a message names it: the object and the offset in it.
fn describe(addr: Addr) -> String {
    match addr.alloc() {
        0 if addr.is_null() => "a null pointer".to_string(),
        0 => format!("the address {:#x}", addr.0),
        Memory::STACK => format!("stack offset {}", addr.offset()),
        id => format!("offset {} of object #{id}", addr.offset()),
    }
}

/// The unsigned integer of the `len` (at most 8) little-endian bytes at `at` in `bytes` (which holds them).
#[inline]
fn load(bytes: &[u8], at: usize, len: u64) -> u64 {
    match len {
        8 => u64::from_le_bytes(bytes[at..at + 8].try_into().expect("8 bytes")),
        4 => u64::from(u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4 bytes"))),
        2 => u64::from(u16::from_le_bytes(bytes[at..at + 2].try_into().expect("2 bytes"))),
        1 => u64::from(bytes[at]),
        _ => bytes[at..at + len as usize].iter().rev().fold(0, |v, b| v << 8 | u64::from(*b)),
    }
}

/// Stores the low `len` (at most 8) bytes of `v` at `at` in `bytes` (which holds them), little-endian.
#[inline]
fn store(bytes: &mut [u8], at: usize, len: u64, v: u64) {
    match len {
        8 => bytes[at..at + 8].copy_from_slice(&v.to_le_bytes()),
        4 => bytes[at..at + 4].copy_from_slice(&(v as u32).to_le_bytes()),
        2 => bytes[at..at + 2].copy_from_slice(&(v as u16).to_le_bytes()),
        1 => bytes[at] = v as u8,
        _ => bytes[at..at + len as usize].copy_from_slice(&v.to_le_bytes()[..len as usize]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_what_was_written() {
        let mut m = Memory::new();
        let a = m.alloc(AllocKind::Heap, 16).unwrap();
        m.write_uint(a.offset_by(8), 4, 0xdead_beef).unwrap();
        assert_eq!(m.read_uint(a.offset_by(8), 4).unwrap(), 0xdead_beef);
        assert_eq!(m.read_uint(a, 8).unwrap(), 0, "allocations start zeroed");
        for len in [1, 2, 3, 8] {
            m.write_uint(a, len, 0x0102_0304_0506_0708).unwrap();
            let kept = if len == 8 { u64::MAX } else { (1 << (len * 8)) - 1 };
            assert_eq!(m.read_uint(a, len).unwrap(), 0x0102_0304_0506_0708 & kept, "{len} bytes");
        }
        assert!(m.write_uint(a.offset_by(12), 8, 1).is_err());
    }

    #[test]
    fn accesses_outside_of_an_object_fault() {
        let mut m = Memory::new();
        let a = m.alloc(AllocKind::Heap, 4).unwrap();
        assert!(m.read_uint(a.offset_by(2), 4).is_err());
        assert!(m.read(Addr::NULL, 1).is_err());
        m.free(a).unwrap();
        let err = m.read(a, 1).unwrap_err();
        assert!(err.0.contains("after it was freed"), "{}", err.0);
    }

    #[test]
    fn literals_are_read_only() {
        let mut m = Memory::new();
        let a = m.alloc(AllocKind::Literal, 2).unwrap();
        assert!(m.write(a, &[1]).is_err());
        assert!(m.write_uint(a, 2, 1).is_err());
    }

    #[test]
    fn the_shadow_of_the_link_counts_follows_the_bytes() {
        let mut m = Memory::new();
        m.audit_links();
        let root = m.alloc(AllocKind::Heap, 8).unwrap();
        let a = m.alloc(AllocKind::Heap, 32).unwrap();
        let linked = |m: &mut Memory| m.links().unwrap().linked(root);
        m.links().unwrap().root_registered(root);
        m.links().unwrap().record(a, root);
        m.links().unwrap().record(a.offset_by(8), root);
        // an overwritten slot holds no link; a write beside the slots changes nothing
        m.write_uint(a.offset_by(16), 8, 1).unwrap();
        assert_eq!(linked(&mut m), 2);
        m.write_uint(a, 8, 0).unwrap();
        assert_eq!(linked(&mut m), 1);
        // copied bytes take their slot along, and the slot ends with its allocation
        let b = m.alloc(AllocKind::Heap, 32).unwrap();
        m.copy(b, a, 32).unwrap();
        assert_eq!(m.links().unwrap().slots_into(root), vec![b.offset_by(8)]);
        m.free(b).unwrap();
        assert_eq!(linked(&mut m), 0);
        // the slots of the frames a stack gives up are gone
        m.resize_stack(64);
        m.links().unwrap().record(Addr::new(Memory::STACK, 48), root);
        m.resize_stack(48);
        assert_eq!(linked(&mut m), 0);
    }

    #[test]
    fn overlapping_copies_move_the_bytes() {
        let mut m = Memory::new();
        let a = m.alloc(AllocKind::Heap, 4).unwrap();
        m.write(a, &[1, 2, 3, 4]).unwrap();
        m.copy(a.offset_by(1), a, 3).unwrap();
        assert_eq!(m.read(a, 4).unwrap(), &[1, 1, 2, 3]);
    }
}
