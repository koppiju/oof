"""lldb support for oof programs: formatters for oof values and breakpoints that stop where a program panics.

Load it with `command script import <dir>/oof_lldb.py` (`oofc debug-support --print-path` prints `<dir>`; `poof debug`
and the VS Code extension do it). It adds

- summaries and children for oof values (`oof_core.py`): `[char]` as text, `[T]`/`[]T` as their elements, `?T` as
  `none`/`some(..)`, enums as their variant with its payload, links and owners as their targets, `Map`/`Set`;
- the command `oof-break-panics`: breakpoints on the runtime's panics and failed runtime checks; when one is hit,
  the innermost frame in oof code is selected, so the debugger shows the oof line of the failing operation.
"""

import os
import sys

import lldb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import oof_core  # noqa: E402

CATEGORY = "oof"

# the runtime functions a panic or a failed runtime check goes through
PANIC_FUNCTIONS = ["oofrt_panic", "oofrt_panic_error", "oofrt_panic_error_text", "oofrt_fail", "oofrt_fail_bounds",
                   "oofrt_stack_fail"]


class LldbValue(oof_core.Value):
    """An `lldb.SBValue` as an `oof_core.Value`."""

    def __init__(self, sb):
        self.sb = sb

    def type_name(self):
        return self.sb.GetType().GetName()

    def field(self, name):
        child = self.sb.GetNonSyntheticValue().GetChildMemberWithName(name)
        return LldbValue(child) if child.IsValid() else None

    def unsigned(self):
        return self.sb.GetValueAsUnsigned(0)

    def enumerator(self):
        text = self.sb.GetValue()
        return text if text and not text[0].isdigit() and text[0] != "-" else None

    def target(self):
        pointer = self.sb.GetNonSyntheticValue()
        pointee = pointer.GetType().GetCanonicalType().GetPointeeType()
        if pointer.GetValueAsUnsigned(0) == 0 or not pointee.IsValid() or pointee.GetByteSize() == 0:
            return None
        return LldbValue(pointer.Dereference())

    def element(self, index):
        pointer = self.sb.GetNonSyntheticValue()
        elem = pointer.GetType().GetCanonicalType().GetPointeeType()
        address = pointer.GetValueAsUnsigned(0) + index * elem.GetByteSize()
        return LldbValue(self.sb.CreateValueFromAddress("[%d]" % index, address, elem))

    def read(self, address, size):
        error = lldb.SBError()
        data = self.sb.GetProcess().ReadMemory(address, size, error)
        return data if error.Success() and data is not None else b""

    def summary(self):
        text = self.sb.GetSummary() or self.sb.GetValue()
        if text:
            return text
        fields = self.members()
        if fields:
            return "(%s)" % ", ".join(oof_core.field_text(name, v) for name, v in fields)
        return "?"

    def members(self):
        sb = self.sb.GetNonSyntheticValue()
        return [(c.GetName(), LldbValue(c)) for c in (sb.GetChildAtIndex(i) for i in range(sb.GetNumChildren()))]


def recognize(sbtype, internal_dict):
    """Whether lldb applies the oof formatters to values of `sbtype`: types named as oof writes them (their checks
    on members happen in `summary`/`Children`)."""
    name = sbtype.GetName() or ""
    return name.startswith(("?", "#", "*", "&", "[", "Map[", "Set[", "Result[")) or is_enum(sbtype)


def is_enum(sbtype):
    """Whether `sbtype` is the structure of an oof enum: its `tag` is an enumeration of the variant names."""
    canonical = sbtype.GetCanonicalType()
    first = canonical.GetFieldAtIndex(0) if canonical.GetNumberOfFields() else None
    return first is not None and first.GetName() == "tag" and \
        oof_core.ENUM_TAG.search(first.GetType().GetName() or "") is not None


def summary(valobj, internal_dict):
    return oof_core.view(LldbValue(valobj)).summary or ""


class Children:
    """The synthetic children of an oof value (`oof_core.View.children`)."""

    def __init__(self, valobj, internal_dict):
        self.valobj = valobj
        self.children = []

    def update(self):
        shown = oof_core.view(LldbValue(self.valobj))
        if shown.children is None:
            plain = self.valobj.GetNonSyntheticValue()
            self.children = [(None, plain.GetChildAtIndex(i)) for i in range(plain.GetNumChildren())]
        else:
            self.children = [(name, value.sb) for name, value in shown.children]
        return False

    def num_children(self):
        return len(self.children)

    def get_child_index(self, name):
        for i, (child_name, value) in enumerate(self.children):
            if (child_name or value.GetName()) == name:
                return i
        return -1

    def get_child_at_index(self, index):
        if not 0 <= index < len(self.children):
            return None
        name, value = self.children[index]
        if name is None or name == value.GetName():
            return value
        return value.CreateValueFromData(name, value.GetData(), value.GetType())

    def has_children(self):
        return bool(self.children)


def oof_frame_index(thread):
    """The index of the innermost frame of oof code in `thread` (None if it has none)."""
    for i in range(thread.GetNumFrames()):
        spec = thread.GetFrameAtIndex(i).GetLineEntry().GetFileSpec()
        if spec.IsValid() and (spec.GetFilename() or "").endswith(".oof"):
            return i
    return None


class SelectOofFrame:
    """Stop hook of the panic breakpoints: when the program stops in one of the runtime's panic functions, selects
    the innermost frame of oof code. (A breakpoint callback cannot do it: lldb selects frame 0 again when it reports
    the stop.)"""

    def __init__(self, target, extra_args, internal_dict):
        self.target = target

    def handle_stop(self, exe_ctx, stream):
        thread = exe_ctx.GetThread()
        if thread.GetStopReason() != lldb.eStopReasonBreakpoint:
            return True
        if thread.GetFrameAtIndex(0).GetFunctionName() not in PANIC_FUNCTIONS:
            return True
        index = oof_frame_index(thread)
        if index is not None:
            thread.SetSelectedFrame(index)
            frame = thread.GetFrameAtIndex(index)
            stream.Print("oof: stopped at %s\n" % frame.GetLineEntry())
        return True


def break_panics(debugger, command, result, internal_dict):
    """`oof-break-panics`: stop where the program panics or a runtime check fails."""
    target = debugger.GetSelectedTarget()
    for name in PANIC_FUNCTIONS:
        target.BreakpointCreateByName(name)
    debugger.HandleCommand("target stop-hook add -P oof_lldb.SelectOofFrame")
    result.AppendMessage("oof: breakpoints on panics and failed runtime checks")


def __lldb_init_module(debugger, internal_dict):
    debugger.HandleCommand("type category define %s" % CATEGORY)
    debugger.HandleCommand(
        "type summary add --category %s --python-function oof_lldb.summary --recognizer-function oof_lldb.recognize"
        % CATEGORY)
    debugger.HandleCommand(
        "type synthetic add --category %s --python-class oof_lldb.Children --recognizer-function oof_lldb.recognize"
        % CATEGORY)
    debugger.HandleCommand("type category enable %s" % CATEGORY)
    debugger.HandleCommand("command script add -o -f oof_lldb.break_panics oof-break-panics")
