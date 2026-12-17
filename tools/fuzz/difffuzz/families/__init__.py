"""The generator families. Each family module documents its shapes and maps their names to functions that add one
scenario to a `Builder` (`SHAPES`). A program of a family holds one or a few scenarios of its shapes.
"""
from dataclasses import dataclass

from ..builder import Builder
from . import element_ranges, object_invariants, raw_pointers, resize, result_ranges, shifts, sync


@dataclass(frozen=True)
class PowerCheck:
    """A compiler built from `buggy` still has holes this family finds; `fixes` closed them (commits of the `preview`
    branch, or the subjects of changes not committed yet). `run.py --check-power` against that compiler must find
    some of them, or the family has lost its power."""
    buggy: str
    fixes: tuple


@dataclass(frozen=True)
class Family:
    name: str
    module: object
    scenarios: tuple
    power: tuple

    @property
    def shapes(self):
        return self.module.SHAPES

    @property
    def summary(self):
        return ' '.join(self.module.__doc__.strip().split('\n\n')[0].split())

    def generate(self, seed, shapes=None):
        """The program of `seed`, made of scenarios of `shapes` (default: all shapes of the family)."""
        b = Builder(seed)
        chosen = [self.shapes[s] for s in shapes] if shapes else list(self.shapes.values())
        for _ in range(b.randint(*self.scenarios)):
            b.choice(chosen)(b)
        return b.program()


SHIFT_KILLS = 'fadd3779d Fix lost kills through links in shifts, assignments and resizes'
STORED_POINTERS = '(not committed yet) Treat pointers to stored pointers as exposing shared links'
SYNC_ROOTS = '(not committed yet) Fix the root types of links to shared-mutable storage'
SYNC_CONVERSIONS = '(not committed yet) Fix links converted to read-only links to shared-mutable storage'

FAMILIES = {f.name: f for f in [
    Family('shifts', shifts, (1, 3), power=(PowerCheck('352c6e537', (SHIFT_KILLS,)),)),
    Family('resize', resize, (1, 3), power=(PowerCheck('352c6e537', (SHIFT_KILLS,)),)),
    Family('element_ranges', element_ranges, (1, 3), power=(
        PowerCheck('c18f6f6d9', ('7c248b79d Fix facts kept across writes through slices of fixed arrays',)),
        PowerCheck('b352cb49c', (
            '(not committed yet) Fix lengths surviving writes that replace an array or slice on the way',
            '(not committed yet) Fix bounds facts ignoring slices of growable arrays in locals')))),
    Family('result_ranges', result_ranges, (1, 2), power=(
        PowerCheck('"Bound results that are elements of a slice parameter" (not committed yet) with the compiler '
                   'part of the change below reverted', (STORED_POINTERS,)),)),
    Family('object_invariants', object_invariants, (1, 1), power=(
        PowerCheck('e154ca97 (tree of the queued preview tip; the holes are still open there)', (
            '(not fixed yet) links into inline parts of a variable that is overwritten whole',)),)),
    Family('raw_pointers', raw_pointers, (1, 3), power=(
        PowerCheck('c18f6f6d9', (
            '51baaa4b4 Fix facts kept across writes through shared links cast to #mut',
            '96f7b2a6a Treat every raw pointer made of a shared link as a possible write',
            'a14b9964c Do not trust foreign code that can hand a read-only pointer back')),
        PowerCheck('b352cb49c', (
            '(not committed yet) Fix facts about places read through raw pointers surviving writes',
            STORED_POINTERS)))),
    Family('sync', sync, (1, 1), power=(
        PowerCheck('the parent of the root-types fix', (SYNC_ROOTS, SYNC_CONVERSIONS)),
        PowerCheck('the parent of the converted-links fix', (SYNC_CONVERSIONS,)))),
]}
