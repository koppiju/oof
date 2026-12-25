//! Textual LLVM IR: scalar types, values, constants and the builder of one function's instructions.
//!
//! The backend keeps every oof value in memory (an `alloca` per local, `mem2reg`/SROA promote them) and moves values
//! of aggregate types with `llvm.memcpy`; only scalars (integers, floats, pointers) are SSA values. So the IR needs no
//! struct types: a place is a `ptr`, a field is a byte offset from it (`getelementptr i8`).

use std::fmt::Write as _;

/// An LLVM scalar type as the backend uses it. `I1` is the type of a `u1` as a value; in memory it is a byte
/// ([`Scalar::in_memory`]), like C's `bool`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Scalar {
    I1,
    I8,
    I16,
    I32,
    I64,
    F32,
    F64,
    Ptr,
}

impl Scalar {
    /// The LLVM name of the type.
    pub(crate) fn name(self) -> &'static str {
        match self {
            Scalar::I1 => "i1",
            Scalar::I8 => "i8",
            Scalar::I16 => "i16",
            Scalar::I32 => "i32",
            Scalar::I64 => "i64",
            Scalar::F32 => "float",
            Scalar::F64 => "double",
            Scalar::Ptr => "ptr",
        }
    }

    /// The integer type with `bits` bits (8, 16, 32 or 64).
    pub(crate) fn int(bits: u32) -> Scalar {
        match bits {
            8 => Scalar::I8,
            16 => Scalar::I16,
            32 => Scalar::I32,
            _ => Scalar::I64,
        }
    }

    /// The size (and alignment) of the type in memory, in bytes.
    pub(crate) fn bytes(self) -> u64 {
        match self {
            Scalar::I1 | Scalar::I8 => 1,
            Scalar::I16 => 2,
            Scalar::I32 | Scalar::F32 => 4,
            Scalar::I64 | Scalar::F64 | Scalar::Ptr => 8,
        }
    }

    /// The number of bits of an integer type.
    pub(crate) fn bits(self) -> u32 {
        match self {
            Scalar::I1 => 1,
            other => other.bytes() as u32 * 8,
        }
    }

    pub(crate) fn is_float(self) -> bool {
        matches!(self, Scalar::F32 | Scalar::F64)
    }

    pub(crate) fn is_int(self) -> bool {
        !self.is_float() && self != Scalar::Ptr
    }

    /// The type a value of this type has in memory: a `u1` is a byte.
    pub(crate) fn in_memory(self) -> Scalar {
        if self == Scalar::I1 { Scalar::I8 } else { self }
    }
}

/// How a narrow integer is widened when it is passed to or returned from a C function (x86-64 System V: the caller
/// extends `bool`, `char`, `short` and their unsigned forms to 32 bits, and clang relies on it).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Ext {
    None,
    Zero,
    Sign,
}

impl Ext {
    /// The attribute, empty for `None`.
    pub(crate) fn attr(self) -> &'static str {
        match self {
            Ext::None => "",
            Ext::Zero => "zeroext",
            Ext::Sign => "signext",
        }
    }
}

/// A scalar as passed across the C ABI: its type and how it is extended.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct AbiScalar {
    pub(crate) ty: Scalar,
    pub(crate) ext: Ext,
}

impl AbiScalar {
    pub(crate) const PTR: AbiScalar = AbiScalar { ty: Scalar::Ptr, ext: Ext::None };
    pub(crate) const I64: AbiScalar = AbiScalar { ty: Scalar::I64, ext: Ext::None };
    pub(crate) const BOOL: AbiScalar = AbiScalar { ty: Scalar::I1, ext: Ext::Zero };

    /// The type as a parameter type, with its extension attribute after it: `i1 zeroext`.
    pub(crate) fn param(self) -> String {
        match self.ext.attr() {
            "" => self.ty.name().to_string(),
            attr => format!("{} {attr}", self.ty.name()),
        }
    }

    /// The type as a result type, with its extension attribute before it: `zeroext i1`.
    pub(crate) fn ret(self) -> String {
        match self.ext.attr() {
            "" => self.ty.name().to_string(),
            attr => format!("{attr} {}", self.ty.name()),
        }
    }
}

/// An SSA value or constant of a scalar type: `%t3`, `42`, `null`, `@oof_str_0`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Value {
    pub(crate) ty: Scalar,
    pub(crate) text: String,
}

impl Value {
    pub(crate) fn new(ty: Scalar, text: impl Into<String>) -> Value {
        Value { ty, text: text.into() }
    }

    /// The integer constant `v` of type `ty`: the bits of `v` that fit, written as the signed number they are
    /// (LLVM rejects decimal constants outside the signed range of the type).
    pub(crate) fn int(ty: Scalar, v: i128) -> Value {
        let unused = 128 - ty.bits();
        match ty {
            Scalar::I1 => Value::bool(v & 1 == 1),
            _ => Value::new(ty, ((v << unused) >> unused).to_string()),
        }
    }

    pub(crate) fn bool(b: bool) -> Value {
        Value::new(Scalar::I1, if b { "true" } else { "false" })
    }

    pub(crate) fn null() -> Value {
        Value::new(Scalar::Ptr, "null")
    }

    pub(crate) fn ptr(text: impl Into<String>) -> Value {
        Value::new(Scalar::Ptr, text)
    }

    /// The float constant `v` of type `ty`, in the hexadecimal form LLVM requires for values that are not exact
    /// decimals (a `float` constant is written as the `double` of the same value).
    pub(crate) fn float(ty: Scalar, v: f64) -> Value {
        let v = if ty == Scalar::F32 { f64::from(v as f32) } else { v };
        Value::new(ty, format!("0x{:016X}", v.to_bits()))
    }

    /// `type value`, as an operand of an instruction.
    pub(crate) fn typed(&self) -> String {
        format!("{} {}", self.ty.name(), self.text)
    }
}

/// The LLVM name of a global symbol: `@name`, quoted if it contains characters LLVM does not allow bare.
pub(crate) fn global(name: &str) -> String {
    if name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$')) {
        format!("@{name}")
    } else {
        format!("@\"{name}\"")
    }
}

/// The LLVM constant of a byte string with a terminating zero: `c"text\00"`.
pub(crate) fn c_string(bytes: &[u8]) -> String {
    let mut terminated = bytes.to_vec();
    terminated.push(0);
    format!("c{}", quoted(&terminated))
}

/// A string as LLVM writes it (a metadata string, or the text of a constant after `c`): `"text"`, every byte that
/// is not printable ASCII (and `"`, `\`) as `\XX`.
pub(crate) fn quoted(bytes: &[u8]) -> String {
    let mut s = String::from("\"");
    for &b in bytes {
        if b.is_ascii_graphic() && b != b'"' && b != b'\\' || b == b' ' {
            s.push(b as char);
        } else {
            let _ = write!(s, "\\{b:02X}");
        }
    }
    s.push('"');
    s
}

/// The instructions of one function, in basic blocks. Allocas go to the entry block, so that LLVM promotes them.
#[derive(Debug, Default)]
pub(crate) struct FnBuilder {
    next: u32,
    allocas: String,
    /// the debug records of the variables (after the allocas, in the entry block)
    declares: String,
    code: String,
    /// the debug location of the instructions being emitted (`!N`), if the module has debug information
    pub(crate) location: Option<String>,
    /// whether the block being written has its terminator
    terminated: bool,
}

impl FnBuilder {
    /// A fresh SSA name.
    pub(crate) fn fresh(&mut self) -> String {
        self.next += 1;
        format!("%t{}", self.next)
    }

    /// A fresh block label (without `%`), named after `hint`.
    pub(crate) fn fresh_label(&mut self, hint: &str) -> String {
        self.next += 1;
        format!("{hint}.{}", self.next)
    }

    /// Appends the instruction `text` (without result).
    pub(crate) fn emit(&mut self, text: impl AsRef<str>) {
        self.ensure_open();
        match &self.location {
            Some(location) => {
                let _ = writeln!(self.code, "  {}, !dbg {location}", text.as_ref());
            }
            None => {
                let _ = writeln!(self.code, "  {}", text.as_ref());
            }
        }
    }

    /// Declares the variable `variable` (a `!DILocalVariable`) to live at `addr`, an alloca (or an offset into
    /// one), from the start of the function; `location` is where it is declared.
    pub(crate) fn declare(&mut self, addr: &Value, variable: &str, location: &str) {
        let _ = writeln!(self.declares, "    #dbg_declare(ptr {}, {variable}, !DIExpression(), {location})", addr.text);
    }

    /// Appends the instruction `text` with a fresh result of type `ty`.
    pub(crate) fn value(&mut self, ty: Scalar, text: impl AsRef<str>) -> Value {
        let name = self.fresh();
        self.emit(format!("{name} = {}", text.as_ref()));
        Value::new(ty, name)
    }

    /// Appends a terminator: the block ends.
    pub(crate) fn terminate(&mut self, text: impl AsRef<str>) {
        self.emit(text);
        self.terminated = true;
    }

    /// Starts the block `label`; the block before falls through to it if it has no terminator.
    pub(crate) fn label(&mut self, label: &str) {
        if !self.terminated && !self.code.is_empty() {
            self.terminate(format!("br label %{label}"));
        }
        let _ = writeln!(self.code, "{label}:");
        self.terminated = false;
    }

    /// Instructions after a terminator (code the generator emits after a `return` or a panic) go to a block of their
    /// own, which nothing branches to.
    fn ensure_open(&mut self) {
        if self.terminated {
            let label = self.fresh_label("dead");
            let _ = writeln!(self.code, "{label}:");
            self.terminated = false;
        }
    }

    /// `br label %target`.
    pub(crate) fn br(&mut self, target: &str) {
        self.terminate(format!("br label %{target}"));
    }

    /// `br i1 cond, label %then, label %else_`.
    pub(crate) fn cond_br(&mut self, cond: &Value, then: &str, else_: &str) {
        self.terminate(format!("br i1 {}, label %{then}, label %{else_}", cond.text));
    }

    /// Stack storage of `size` bytes aligned to `align` in the entry block; returns its address.
    pub(crate) fn alloca(&mut self, size: u64, align: u64) -> Value {
        let name = self.fresh();
        let _ = writeln!(self.allocas, "  {name} = alloca [{} x i8], align {}", size.max(1), align.max(1));
        Value::ptr(name)
    }

    /// The address `offset` bytes after `ptr` (an alloca), computed in the entry block.
    pub(crate) fn entry_offset(&mut self, ptr: &Value, offset: u64) -> Value {
        if offset == 0 {
            return ptr.clone();
        }
        let name = self.fresh();
        let _ = writeln!(self.allocas, "  {name} = getelementptr inbounds i8, ptr {}, i64 {offset}", ptr.text);
        Value::ptr(name)
    }

    /// The address `offset` bytes after `ptr`.
    pub(crate) fn offset(&mut self, ptr: &Value, offset: u64) -> Value {
        if offset == 0 {
            return ptr.clone();
        }
        self.value(Scalar::Ptr, format!("getelementptr inbounds i8, ptr {}, i64 {offset}", ptr.text))
    }

    /// The address of the element `index` (an `i64`) of elements of `size` bytes starting at `ptr`.
    pub(crate) fn element(&mut self, ptr: &Value, index: &Value, size: u64) -> Value {
        let scaled = match size {
            1 => index.clone(),
            _ => self.value(Scalar::I64, format!("mul i64 {}, {size}", index.text)),
        };
        self.value(Scalar::Ptr, format!("getelementptr i8, ptr {}, i64 {}", ptr.text, scaled.text))
    }

    /// Loads a scalar of type `ty` from `ptr` (a `u1` is loaded as a byte and compared with zero).
    pub(crate) fn load(&mut self, ty: Scalar, ptr: &Value) -> Value {
        let mem = ty.in_memory();
        let v = self.value(mem, format!("load {}, ptr {}, align {}", mem.name(), ptr.text, mem.bytes()));
        if ty == Scalar::I1 { self.value(Scalar::I1, format!("icmp ne i8 {}, 0", v.text)) } else { v }
    }

    /// Stores the scalar `v` to `ptr` (a `u1` as a byte).
    pub(crate) fn store(&mut self, v: &Value, ptr: &Value) {
        let v = if v.ty == Scalar::I1 { self.value(Scalar::I8, format!("zext i1 {} to i8", v.text)) } else { v.clone() };
        self.emit(format!("store {}, ptr {}, align {}", v.typed(), ptr.text, v.ty.bytes()));
    }

    /// Copies `size` bytes from `src` to `dst` (which are the same or do not overlap).
    pub(crate) fn memcpy(&mut self, dst: &Value, src: &Value, size: u64) {
        if size > 0 && dst.text != src.text {
            self.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {size}, i1 false)", dst.text, src.text));
        }
    }

    /// Sets `size` bytes at `dst` to zero.
    pub(crate) fn zero(&mut self, dst: &Value, size: u64) {
        if size > 0 {
            self.emit(format!("call void @llvm.memset.p0.i64(ptr {}, i8 0, i64 {size}, i1 false)", dst.text));
        }
    }

    /// Converts the integer `v` to the integer type `to`: truncated, or extended with its sign if `signed`.
    pub(crate) fn int_cast(&mut self, v: &Value, to: Scalar, signed: bool) -> Value {
        let (from_bits, to_bits) = (v.ty.bits(), to.bits());
        let op = match from_bits.cmp(&to_bits) {
            std::cmp::Ordering::Equal => return Value::new(to, v.text.clone()),
            std::cmp::Ordering::Greater => "trunc",
            std::cmp::Ordering::Less if signed && v.ty != Scalar::I1 => "sext",
            std::cmp::Ordering::Less => "zext",
        };
        self.value(to, format!("{op} {} to {}", v.typed(), to.name()))
    }

    /// The function body: the entry block with the allocas, then the blocks (the first one, `start`, follows the
    /// entry block).
    pub(crate) fn finish(mut self) -> String {
        if !self.terminated {
            self.terminate("unreachable");
        }
        format!("entry:\n{}{}  br label %start\n{}", self.allocas, self.declares, self.code)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strings_escape_everything_but_printable_ascii() {
        assert_eq!(c_string(b"a \"b\"\\\n"), "c\"a \\22b\\22\\5C\\0A\\00\"");
    }

    #[test]
    fn float_constants_are_exact() {
        assert_eq!(Value::float(Scalar::F64, 1.0).text, "0x3FF0000000000000");
        // 0.1 as a float is a different double than 0.1
        assert_eq!(Value::float(Scalar::F32, 0.1).text, format!("0x{:016X}", f64::from(0.1f32).to_bits()));
    }

    #[test]
    fn integer_constants_are_written_signed() {
        assert_eq!(Value::int(Scalar::I64, u64::MAX as i128).text, "-1");
        assert_eq!(Value::int(Scalar::I8, 200).text, "-56");
        assert_eq!(Value::int(Scalar::I32, 7).text, "7");
        assert_eq!(Value::int(Scalar::I1, 1).text, "true");
    }

    #[test]
    fn globals_are_quoted_when_needed() {
        assert_eq!(global("oof_f_1"), "@oof_f_1");
        assert_eq!(global("a-b"), "@\"a-b\"");
    }

    #[test]
    fn blocks_fall_through_and_code_after_a_terminator_is_dead() {
        let mut b = FnBuilder::default();
        b.label("start");
        b.emit("call void @f()");
        b.label("bb1");
        b.terminate("ret void");
        b.emit("call void @g()");
        let text = b.finish();
        assert!(text.contains("br label %bb1\nbb1:"), "{text}");
        assert!(text.contains("ret void\ndead."), "{text}");
        assert!(text.ends_with("unreachable\n"), "{text}");
    }
}
