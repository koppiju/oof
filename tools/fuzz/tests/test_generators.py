"""Unit tests of the generators and the reducer (no compiler needed): `python3 -m unittest discover -s tests`
from `tools/fuzz`."""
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

    def test_families_document_their_power_check(self):
        for family in FAMILIES.values():
            self.assertTrue(family.power and all(c.buggy and c.fixes for c in family.power), family.name)
            for shape in family.shapes:
                self.assertIn(shape, family.module.__doc__, f'{family.name}: shape {shape} is not documented')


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
