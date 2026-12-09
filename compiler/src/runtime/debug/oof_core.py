"""How oof values look in a debugger: the part of the pretty printers that does not depend on the debugger.

The compiler names the DWARF types of oof values as the program writes them (`passes/10_llvm/debug/types.rs`):
`[u32]`, `[]char`, `?Point`, `Map[u32, [char]]`, `Shape` (an enum: `tag` and the union `u` of the payloads). The
adapters `oof_lldb.py` and `oof_gdb.py` wrap the debugger's values in the small interface `Value` below; `view`
decides how a value is shown: a one-line summary and the children (name, value) a front end expands.
"""

import re

# the most elements shown of an array, the most bytes of a text
MAX_CHILDREN = 1000
MAX_TEXT = 4096


class Value:
    """The interface an adapter implements for one value of the debugged program."""

    def type_name(self):
        """The name of the value's type as declared (a typedef keeps its own name: `?&Node`, `&Node`)."""
        raise NotImplementedError

    def field(self, name):
        """The member `name` of a structure (through typedefs), or None."""
        raise NotImplementedError

    def unsigned(self):
        """The value of a scalar (an address for a pointer) as an unsigned integer."""
        raise NotImplementedError

    def enumerator(self):
        """The name of the enumerator a value of an enumeration type holds (None if it holds none)."""
        raise NotImplementedError

    def target(self):
        """The value a pointer points to (None for a null pointer or a pointer to `void`)."""
        raise NotImplementedError

    def element(self, index):
        """The element `index` of the array a pointer points to."""
        raise NotImplementedError

    def read(self, address, size):
        """`size` bytes of the program's memory at `address`."""
        raise NotImplementedError

    def summary(self):
        """How the debugger shows the value by itself (with the formatters applied), a short text."""
        raise NotImplementedError

    def members(self):
        """The members (name, Value) of a structure, in order (none for other values)."""
        raise NotImplementedError


class Renamed(Value):
    """`value` seen as a value of the type `name` (the payload of an optional whose `none` is a null pointer has the
    representation of the optional itself)."""

    def __init__(self, value, name):
        self.value, self.name = value, name

    def type_name(self):
        return self.name

    def field(self, name):
        return self.value.field(name)

    def unsigned(self):
        return self.value.unsigned()

    def enumerator(self):
        return self.value.enumerator()

    def target(self):
        return self.value.target()

    def element(self, index):
        return self.value.element(index)

    def read(self, address, size):
        return self.value.read(address, size)

    def summary(self):
        return self.value.summary()

    def members(self):
        return self.value.members()


class View:
    """How a value is shown: `summary` (None: as the debugger shows it), `children` [(name, Value)] (None: the
    value's own members) and whether it is text (`hint`: 'string', 'array' or 'map', for gdb)."""

    def __init__(self, summary=None, children=None, hint=None):
        self.summary = summary
        self.children = children
        self.hint = hint


TEXT = re.compile(r"^\[\](mut )?char$|^\[char\]$")
GROWABLE = re.compile(r"^\[(?!\])(.*)\]$")
SLICE = re.compile(r"^\[\](mut )?(.+)$")
POINTER = re.compile(r"^(#|\*|&)(mut |sync )?(.+)$")
ENUM_TAG = re.compile(r"::<variant>$")


def kind(value):
    """What kind of oof value `value` is: 'text', 'growable', 'slice', 'optional', 'pointer', 'link', 'map', 'set',
    'enum', 'result', or None (shown as the debugger shows it)."""
    name = value.type_name() or ""
    if TEXT.match(name):
        return "text"
    if name.startswith("?"):
        return "optional"
    if POINTER.match(name):
        return "link" if value.field("ptr") is not None and value.field("root") is not None else "pointer"
    if SLICE.match(name):
        return "slice"
    if GROWABLE.match(name) and value.field("data") is not None:
        return "growable"
    if name.startswith("Map[") and value.field("entries") is not None and value.field("index") is not None:
        return "map"
    if name.startswith("Set[") and value.field("map") is not None:
        return "set"
    tag = value.field("tag")
    if tag is not None and ENUM_TAG.search(tag.type_name() or ""):
        return "enum"
    if name.startswith("Result[") and value.field("err") is not None:
        return "result"
    return None


# how deeply summaries are nested (a summary shows the summaries of its parts; a cyclic structure would never end)
MAX_DEPTH = 4
_depth = 0


def view(value):
    """How `value` is shown (see `View`); below `MAX_DEPTH` nested summaries, a value is `...`."""
    global _depth
    show = VIEWS.get(kind(value))
    if show is None:
        return View()
    if _depth >= MAX_DEPTH:
        return View("...", None)
    _depth += 1
    try:
        return show(value)
    finally:
        _depth -= 1


def text_view(value):
    data, length = sequence(value)
    if data is None or length == 0:
        return View('""', [], "string")
    raw = value.read(data, min(length, MAX_TEXT))
    more = "..." if length > MAX_TEXT else ""
    return View(quote(raw.decode("utf-8", "replace")) + more, [], "string")


def elements_view(value):
    data, length = sequence(value)
    pointer = value.field("data") if value.field("data") is not None else value.field("ptr")
    if data is None or pointer is None:
        return View("[]", [], "array")
    children = [("[%d]" % i, pointer.element(i)) for i in range(min(length, MAX_CHILDREN))]
    return View("len=%d" % length, children, "array")


def optional_view(value):
    some = value.field("some")
    if some is not None:
        if not some.unsigned():
            return View("none", [])
        inner = value.field("val")
        return View("some(%s)" % inner.summary() if inner is not None else "some", inner_children(inner))
    # `none` is a null pointer: the value itself, or the `ptr` of a slice or counted link
    pointer = value.field("ptr")
    address = (pointer if pointer is not None else value).unsigned()
    if address == 0:
        return View("none", [])
    shown = view(Renamed(value, value.type_name()[1:]))
    if shown.summary is None:
        return View("some(0x%x)" % address, shown.children)
    return View("some(%s)" % shown.summary, shown.children)


def pointer_view(value):
    pointer = value.field("ptr") if value.field("ptr") is not None else value
    if pointer.unsigned() == 0:
        return View("null", [])
    target = pointer.target()
    if target is None:
        return View(None, None)
    return View(target.summary(), inner_children(target))


def map_view(value):
    entries = value.field("entries")
    data, length = sequence(entries)
    pointer = entries.field("data")
    children = []
    for i in range(min(length, MAX_CHILDREN)):
        entry = pointer.element(i)
        children.append(("[%s]" % entry.field("key").summary(), entry.field("value")))
    return View("len=%d" % length, children, "map")


def set_view(value):
    entries = value.field("map").field("entries")
    data, length = sequence(entries)
    pointer = entries.field("data")
    children = [("[%d]" % i, pointer.element(i).field("key")) for i in range(min(length, MAX_CHILDREN))]
    return View("len=%d" % length, children, "array")


def enum_view(value):
    variant = value.field("tag").enumerator()
    if variant is None:
        return View("<invalid variant %d>" % value.field("tag").unsigned(), [])
    union = value.field("u")
    payload = union.field(variant) if union is not None else None
    fields = payload.members() if payload is not None else []
    if not fields:
        return View(variant, [])
    shown = ", ".join(field_text(name, v) for name, v in fields)
    return View("%s(%s)" % (variant, shown), fields)


def result_view(value):
    word = value.field("err").unsigned()
    if word == 0:
        val = value.field("val")
        return View("Ok(%s)" % val.summary() if val is not None else "Ok", inner_children(val))
    error = value.field("e")
    if error is not None:
        return View("Err(%s)" % error.summary(), inner_children(error))
    return View("Err(#%d)" % word, [])


VIEWS = {
    "text": text_view,
    "growable": elements_view,
    "slice": elements_view,
    "optional": optional_view,
    "pointer": pointer_view,
    "link": pointer_view,
    "map": map_view,
    "set": set_view,
    "enum": enum_view,
    "result": result_view,
}


def sequence(value):
    """The address of the elements and their number of a growable array or slice (None, 0 if empty)."""
    pointer = value.field("data") if value.field("data") is not None else value.field("ptr")
    length = value.field("len")
    if pointer is None or length is None:
        return None, 0
    address = pointer.unsigned()
    return (address or None), (length.unsigned() if address else 0)


def inner_children(value):
    """The children shown for a value inside another one (the payload of an optional, the target of a link)."""
    if value is None:
        return []
    shown = view(value)
    return shown.children if shown.children is not None else value.members()


def field_text(name, value):
    """A field in a summary: `name: value`, or just the value for a positional field (`0`, `1`)."""
    return value.summary() if name.isdigit() else "%s: %s" % (name, value.summary())


def quote(text):
    """`text` as an oof string literal."""
    escaped = text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t")
    return '"%s"' % escaped


def source_name(shown):
    """The source name of a variable the debugger shows: a later variable of the same name in a sibling block is
    named `name__<index>` (`passes/10_llvm/debug/names.rs`)."""
    match = re.match(r"^(.+)__\d+$", shown)
    return match.group(1) if match else shown
