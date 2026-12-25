"""Tests of `oof_core` with values made up in Python (no debugger needed): `python3 -m unittest test_oof_core`."""

import unittest

import oof_core


class Fake(oof_core.Value):
    """A value of type `name`: a scalar (`scalar`, an enumerator name `label`), a structure (`fields`, in order) or a
    pointer to `elements` (its address is `scalar`, non-zero unless null)."""

    MEMORY = {}

    def __init__(self, name, scalar=0, fields=None, elements=None, label=None, text=None):
        self.name, self.scalar, self.fields, self.elements, self.label = name, scalar, fields, elements, label
        if text is not None:
            Fake.MEMORY[scalar] = text

    def type_name(self):
        return self.name

    def field(self, name):
        return dict(self.fields or []).get(name)

    def unsigned(self):
        return self.scalar

    def enumerator(self):
        return self.label

    def target(self):
        return self.elements[0] if self.scalar and self.elements else None

    def element(self, index):
        return self.elements[index]

    def read(self, address, size):
        return Fake.MEMORY[address][:size]

    def summary(self):
        shown = oof_core.view(self)
        if shown.summary is not None:
            return shown.summary
        if self.fields is not None:
            # as the adapters show a structure without a view of its own
            return "(%s)" % ", ".join(oof_core.field_text(n, v) for n, v in self.fields)
        return self.label or str(self.scalar)

    def members(self):
        return list(self.fields or [])


def u32(n):
    return Fake("u32", n)


def growable(name, elements):
    data = Fake("*", 0x1000 if elements else 0, elements=elements)
    return Fake(name, fields=[("data", data), ("len", u32(len(elements))), ("cap", u32(len(elements)))])


class Views(unittest.TestCase):
    def test_text_is_a_string(self):
        data = Fake("*", 0x2000, text="hé\"llo".encode())
        value = Fake("[char]", fields=[("data", data), ("len", u32(7)), ("cap", u32(8))])
        self.assertEqual(oof_core.view(value).summary, '"hé\\"llo"')
        slice_ = Fake("[]char", fields=[("ptr", data), ("len", u32(2))])
        self.assertEqual(oof_core.view(slice_).summary, '"hé"'[:2] + '�"')

    def test_growable_arrays_list_their_elements(self):
        shown = oof_core.view(growable("[u32]", [u32(1), u32(2)]))
        self.assertEqual(shown.summary, "len=2")
        self.assertEqual([(n, v.scalar) for n, v in shown.children], [("[0]", 1), ("[1]", 2)])
        self.assertEqual(oof_core.view(growable("[u32]", [])).summary, "[]")

    def test_optionals_are_none_or_some(self):
        some = Fake("?u32", fields=[("some", Fake("u1", 1)), ("val", u32(7))])
        none = Fake("?u32", fields=[("some", Fake("u1", 0)), ("val", u32(0))])
        self.assertEqual(oof_core.view(some).summary, "some(7)")
        self.assertEqual(oof_core.view(none).summary, "none")
        self.assertEqual(oof_core.view(Fake("?&Node", 0)).summary, "none")
        node = Fake("Node", fields=[("value", u32(5))])
        self.assertEqual(oof_core.view(Fake("?&Node", 0x10, elements=[node])).summary, "some((value: 5))")
        text = Fake("*", 0x3000, text=b"hi")
        some_text = Fake("?[]char", fields=[("ptr", text), ("len", u32(2))])
        self.assertEqual(oof_core.view(some_text).summary, 'some("hi")')

    def test_enums_show_their_variant_and_payload(self):
        payload = Fake("Shape::Rect", fields=[("w", Fake("f32", 2)), ("h", Fake("f32", 3))])
        tag = Fake("Shape::<variant>", 1, label="Rect")
        shape = Fake("Shape", fields=[("tag", tag), ("u", Fake("", fields=[("Rect", payload)]))])
        self.assertEqual(oof_core.view(shape).summary, "Rect(w: 2, h: 3)")
        plain = Fake("Color", fields=[("tag", Fake("Color::<variant>", 0, label="Red"))])
        self.assertEqual(oof_core.view(plain).summary, "Red")

    def test_links_show_their_target(self):
        node = Fake("Node", fields=[("value", u32(5))])
        self.assertEqual(oof_core.view(Fake("&Node", 0x10, elements=[node])).children[0][1].scalar, 5)
        self.assertEqual(oof_core.view(Fake("#Node", 0)).summary, "null")

    def test_cyclic_structures_end(self):
        node = Fake("Node", fields=[])
        link = Fake("?&Node", 0x10, elements=[node])
        node.fields = [("next", link)]
        self.assertEqual(oof_core.view(link).summary, "some((next: some((next: ...))))")

    def test_maps_list_keys_and_values(self):
        entry = Fake("Entry[u32, u32]", fields=[("key", u32(1)), ("value", u32(10))])
        entries = growable("[Entry[u32, u32]]", [entry])
        m = Fake("Map[u32, u32]", fields=[("entries", entries), ("index", growable("[u32]", []))])
        shown = oof_core.view(m)
        self.assertEqual((shown.summary, shown.children[0][0], shown.children[0][1].scalar), ("len=1", "[1]", 10))

    def test_results_are_ok_or_err(self):
        ok = Fake("Result[u32, E]", fields=[("err", u32(0)), ("val", u32(4))])
        err = Fake("Result[u32, E]", fields=[("err", u32(3)), ("val", u32(0))])
        self.assertEqual(oof_core.view(ok).summary, "Ok(4)")
        self.assertEqual(oof_core.view(err).summary, "Err(#3)")

    def test_other_values_are_left_to_the_debugger(self):
        self.assertIsNone(oof_core.kind(Fake("Point", fields=[("x", u32(1))])))
        self.assertIsNone(oof_core.view(u32(3)).summary)

    def test_shown_names_map_back_to_source_names(self):
        self.assertEqual(oof_core.source_name("i__7"), "i")
        self.assertEqual(oof_core.source_name("total"), "total")


if __name__ == "__main__":
    unittest.main()
