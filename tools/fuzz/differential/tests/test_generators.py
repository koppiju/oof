"""Unit tests of the generators and the reducer (no compiler needed): `python3 -m unittest discover -s tests`
from `tools/fuzz/differential`."""
import re
import unittest

from difffuzz.families import FAMILIES
from difffuzz.reduce import reduce_lines
from run import seed_range

SEEDS = range(1, 41)


class GeneratorTests(unittest.TestCase):
    def test_same_seed_same_program(self):
        for family in FAMILIES.values():
            for seed in SEEDS:
                self.assertEqual(family.generate(seed), family.generate(seed), f'{family.name} {seed}')

    def test_seeds_differ(self):
        for family in FAMILIES.values():
            programs = {family.generate(seed) for seed in SEEDS}
            self.assertGreater(len(programs), len(SEEDS) // 2, family.name)

    def test_every_shape_makes_a_balanced_program_with_main(self):
        for family in FAMILIES.values():
            for shape in family.shapes:
                for seed in range(1, 11):
                    text = family.generate(seed, [shape])
                    where = f'{family.name}/{shape} {seed}'
                    self.assertIn('\nu8 main() {\n', text, where)
                    self.assertEqual(text.count('{'), text.count('}'), where)
                    self.assertEqual(text.count('('), text.count(')'), where)

    def test_no_item_is_declared_twice(self):
        for family in FAMILIES.values():
            for seed in SEEDS:
                text = family.generate(seed)
                names = re.findall(r'^struct (\w+)', text, re.M) + re.findall(r'^sync [^=]* (\w+) =', text, re.M)
                self.assertEqual(len(names), len(set(names)), f'{family.name} {seed}')

    def test_families_document_their_power_check(self):
        for family in FAMILIES.values():
            self.assertTrue(family.power and all(c.buggy and c.fixes for c in family.power), family.name)
            for shape in family.shapes:
                self.assertIn(shape, family.module.__doc__, f'{family.name}: shape {shape} is not documented')


class SyncFamilyTests(unittest.TestCase):
    """Every step of the `sync` family is reached by some seed of some shape."""

    def programs(self, shape):
        return [FAMILIES['sync'].generate(seed, [shape]) for seed in SEEDS]

    def scenarios(self, shape):
        """The scenario functions and `main` of the programs of `shape`, without the shared declarations."""
        return '\n'.join(text[text.index('i64 sc'):] for text in self.programs(shape))

    def test_every_storage_ends_in_each_of_its_ways(self):
        ends = {'heap_owner': ['p = new Cell(7', 'drop_owner(p)'], 'read_only_owner': ['p = new Cell(8', 'drop_ro(p)'],
                'field_owner': ['o.inner = new', 'o = new Outer'], 'array_owner': ['a.pop()', 'a[0] = new'],
                'optional_owner': ['opt = none', 'opt = some(new Cell(12']}
        for shape, ways in ends.items():
            text = self.scenarios(shape)
            for way in ways:
                self.assertIn(way, text, shape)

    def test_links_reach_every_holder(self):
        for shape in FAMILIES['sync'].shapes:
            text = self.scenarios(shape)
            for step in ['keep_r(', 'hold_r(&mut *h,', 'links.push(', 'stash_to_h(', 'h_to_stash(']:
                self.assertIn(step, text, shape)
        writable = '\n'.join(self.scenarios(shape) for shape in ['local_storage', 'heap_owner', 'field_owner',
                                                                 'array_owner'])
        for step in ['keep_w(&mut', 'hold_w(&mut *h, &mut', 'ro(&mut', 'keep_r(&mut', 'links.push(&mut',
                     '&sync Cell lr', 'thread::spawn grow(']:
            self.assertIn(step, writable)

    def test_read_only_storage_has_no_writable_link(self):
        for shape in ['read_only_owner', 'optional_owner']:
            text = self.scenarios(shape)
            self.assertNotIn('&mut *p', text, shape)
            self.assertNotIn('ro(&', text, shape)


class ReducerTests(unittest.TestCase):
    def test_keeps_only_the_lines_the_predicate_needs(self):
        text = '\n'.join(f'line {i}' for i in range(40))
        reduced = reduce_lines(text, lambda t: 'line 7' in t and 'line 31' in t)
        self.assertEqual(reduced, 'line 7\nline 31')


class SeedRangeTests(unittest.TestCase):
    def test_range_excludes_the_end(self):
        self.assertEqual(list(seed_range('3..6')), [3, 4, 5])
        self.assertEqual(list(seed_range('9')), [9])


if __name__ == '__main__':
    unittest.main()
