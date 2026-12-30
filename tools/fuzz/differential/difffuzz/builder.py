"""The program builder every generator family writes into.

A program is a list of top-level items (each added at most once per key, so helpers shared by several scenarios are
declared once), the `extern "C"` declarations and `use` lines the items need, and the statements of `main`. All
randomness goes through the builder's own `random.Random`, so a program depends only on its seed.
"""
import random

INT_RANGE = {
    'u8': (0, 2**8 - 1), 'u16': (0, 2**16 - 1), 'u32': (0, 2**32 - 1), 'u64': (0, 2**64 - 1), 'usize': (0, 2**64 - 1),
    'i8': (-2**7, 2**7 - 1), 'i16': (-2**15, 2**15 - 1), 'i32': (-2**31, 2**31 - 1), 'i64': (-2**63, 2**63 - 1),
}


def int_lit(value, ty):
    """An oof literal of type `ty` for `value`, clamped into the range of the type."""
    lo, hi = INT_RANGE[ty]
    value = max(lo, min(hi, value))
    if value == lo and ty == 'i64':
        return '(-9223372036854775807i64 - 1)'
    return f'{value}{ty}' if value >= 0 else f'({value}{ty})'


def indent(lines, prefix='    '):
    """The lines (each of them may hold several lines) as one text, every line indented by `prefix`."""
    return ''.join(f'{prefix}{line}\n' for line in '\n'.join(lines).split('\n'))


def nested(text, prefix='    '):
    """The lines of `text`, each indented by `prefix`, as a list."""
    return [prefix + line for line in text.split('\n')]


def unsafe_block(text):
    """The statements of `text` in an `unsafe` block, as a list of lines."""
    return ['unsafe {', *nested(text), '}']


class Builder:
    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.items = []
        self._item_keys = set()
        self.uses = {'std.io'}
        self.externs = set()
        self.main = []
        self._counter = 0

    def choice(self, options):
        return self.rng.choice(options)

    def chance(self, probability):
        return self.rng.random() < probability

    def randint(self, lo, hi):
        return self.rng.randint(lo, hi)

    def fresh(self, prefix):
        """A name not used before in this program."""
        self._counter += 1
        return f'{prefix}{self._counter}'

    def item(self, key, text):
        """Adds the top-level item `text` unless an item with the same key was added before."""
        if key not in self._item_keys:
            self._item_keys.add(key)
            self.items.append(text)

    def function(self, signature, body):
        """Adds the function `signature { body }`; `body` is a list of lines."""
        self.items.append(f'{signature} {{\n{indent(body)}}}')

    def print_call(self, name, args=''):
        """Makes `main` print the result of `name(args)`."""
        self.main.append(f'io::println(f"{name} {{{name}({args})}}")')

    def program(self):
        head = ''.join(f'use {u}\n' for u in sorted(self.uses))
        if self.externs:
            head += 'extern "C" {\n' + ''.join(f'    {e}\n' for e in sorted(self.externs)) + '}\n'
        return head + '\n'.join(self.items) + '\n\nu8 main() {\n' + indent(self.main + ['0']) + '}\n'
