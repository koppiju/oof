"""gdb support for oof programs: pretty printers for oof values and breakpoints that stop where a program panics.

Load it with `source <dir>/oof_gdb.py` (`oofc debug-support --print-path` prints `<dir>`; `poof debug --gdb` does it).
It adds the pretty printers of `oof_core.py` and the command `oof-break-panics` (breakpoints on the runtime's panics
and failed runtime checks; when the program stops in one, the innermost frame of oof code is selected).
"""

import os
import sys

import gdb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import oof_core  # noqa: E402

PANIC_FUNCTIONS = ["oofrt_panic", "oofrt_panic_error", "oofrt_panic_error_text", "oofrt_fail", "oofrt_fail_bounds",
                   "oofrt_stack_fail"]


class GdbValue(oof_core.Value):
    """A `gdb.Value` as an `oof_core.Value`."""

    def __init__(self, value):
        self.value = value

    def type_name(self):
        return self.value.type.name or str(self.value.type)

    def field(self, name):
        stripped = self.value.type.strip_typedefs()
        if stripped.code not in (gdb.TYPE_CODE_STRUCT, gdb.TYPE_CODE_UNION):
            return None
        if not any(f.name == name for f in stripped.fields()):
            return None
        return GdbValue(self.value[name])

    def unsigned(self):
        stripped = self.value.type.strip_typedefs()
        if stripped.code == gdb.TYPE_CODE_PTR:
            return int(self.value.cast(gdb.lookup_type("unsigned long")))
        return int(self.value) & ((1 << (8 * stripped.sizeof)) - 1)

    def enumerator(self):
        text = str(self.value)
        return text if text and not text[0].isdigit() and text[0] != "-" else None

    def target(self):
        stripped = self.value.type.strip_typedefs()
        if self.unsigned() == 0 or stripped.target().code == gdb.TYPE_CODE_VOID:
            return None
        return GdbValue(self.value.cast(stripped).dereference())

    def element(self, index):
        return GdbValue((self.value.cast(self.value.type.strip_typedefs()) + index).dereference())

    def read(self, address, size):
        return bytes(gdb.selected_inferior().read_memory(address, size))

    def summary(self):
        printer = lookup(self.value)
        if printer is not None:
            text = printer.to_string()
            if text is not None:
                return text
        return str(self.value)

    def members(self):
        stripped = self.value.type.strip_typedefs()
        if stripped.code not in (gdb.TYPE_CODE_STRUCT, gdb.TYPE_CODE_UNION):
            return []
        return [(f.name, GdbValue(self.value[f.name])) for f in stripped.fields()]


class Printer:
    """The pretty printer of one oof value (`oof_core.View`)."""

    def __init__(self, value, shown):
        self.value = value
        self.shown = shown

    def to_string(self):
        return self.shown.summary

    def children(self):
        children = self.shown.children
        if children is None:
            return iter([])
        if self.shown.hint == "map":
            return iter([item for name, v in children for item in ((name, name), (name, v.value))])
        return iter([(name, v.value) for name, v in children])

    def display_hint(self):
        return None if self.shown.hint == "string" else self.shown.hint


def lookup(value):
    """The printer of `value` if it is an oof value with a view of its own."""
    wrapped = GdbValue(value)
    if oof_core.kind(wrapped) is None:
        return None
    return Printer(wrapped, oof_core.view(wrapped))


class OofFrameSelector:
    """Selects the innermost frame of oof code when the program stops in a panic breakpoint."""

    def __init__(self):
        self.breakpoints = set()

    def __call__(self, event):
        if not isinstance(event, gdb.BreakpointEvent):
            return
        if not any(b.number in self.breakpoints for b in event.breakpoints):
            return
        frame = gdb.newest_frame()
        while frame is not None:
            symtab = frame.find_sal().symtab
            if symtab is not None and symtab.filename.endswith(".oof"):
                frame.select()
                gdb.execute("frame", to_string=False)
                return
            frame = frame.older()


SELECTOR = OofFrameSelector()


class BreakPanics(gdb.Command):
    """oof-break-panics: stop where the program panics or a runtime check fails."""

    def __init__(self):
        super().__init__("oof-break-panics", gdb.COMMAND_BREAKPOINTS)

    def invoke(self, argument, from_tty):
        # a function the program does not link stays a pending breakpoint, without asking
        gdb.execute("set breakpoint pending on")
        for name in PANIC_FUNCTIONS:
            SELECTOR.breakpoints.add(gdb.Breakpoint(name, internal=False).number)
        print("oof: breakpoints on panics and failed runtime checks")


gdb.pretty_printers.append(lookup)
gdb.events.stop.connect(SELECTOR)
BreakPanics()
