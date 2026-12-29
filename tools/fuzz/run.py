#!/usr/bin/env python3
"""Differential soundness fuzzer for the check eliminations of the oof compiler. See README.md.

    run.py --family shifts --seeds 1..300 --jobs 4 --oofc compiler/target/release/oofc
    run.py --family all --seeds 1..100 --oofc PATH --asan --reduce
    run.py --family resize --seeds 1..300 --oofc OLD_OOFC --check-power --reference NEW_OOFC
    run.py --family shifts --print 17
    run.py --list
"""
import argparse
import collections
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from difffuzz.families import FAMILIES  # noqa: E402
from difffuzz.oracle import ASAN_CFLAGS, AGREE, REJECT, VERDICTS, Oracle  # noqa: E402
from difffuzz.reduce import reduce_lines  # noqa: E402

HAND_BACK_SOURCE = os.path.join(HERE, 'exlib', 'hand_back.c')
HAND_BACK_FUNCTIONS = ('ex_unconst', 'ex_endp')


def seed_range(text):
    """`A..B` (B excluded) or a single seed `A`."""
    lo, sep, hi = text.partition('..')
    return range(int(lo), int(hi) if sep else int(lo) + 1)


def parse_args(argv):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--family', help=f'one of {", ".join(FAMILIES)}, or all')
    p.add_argument('--shape', action='append', help='only scenarios of this shape (repeatable)')
    p.add_argument('--seeds', type=seed_range, default=range(1, 101), help='A..B, B excluded (default 1..101)')
    p.add_argument('--jobs', type=int, default=4, help='programs judged in parallel (default 4)')
    p.add_argument('--oofc', help='the compiler under test')
    p.add_argument('--asan', action='store_true', help=f'build both modes with OOFC_CFLAGS += "{ASAN_CFLAGS}"')
    p.add_argument('--out', default='difffuzz-findings', help='directory for the reproducers of findings')
    p.add_argument('--work-dir', help='temporary files (default: a new directory under $TMPDIR)')
    p.add_argument('--reduce', action='store_true', help='shrink the reproducers with the line-based reducer')
    p.add_argument('--run-timeout', type=int, default=10, help='seconds per run of a built program (default 10)')
    p.add_argument('--check-power', action='store_true',
                   help='--oofc is a compiler with known holes: report the hit rate instead of findings')
    p.add_argument('--reference', help='with --check-power: count only hits on which this compiler agrees')
    p.add_argument('--print', type=int, metavar='SEED', help='print the program of SEED and exit')
    p.add_argument('--list', action='store_true', help='list the families, their shapes and their power checks')
    args = p.parse_args(argv)
    if not args.list and not args.family:
        p.error('--family is required')
    if args.family and args.family != 'all' and args.family not in FAMILIES:
        p.error(f'unknown family {args.family!r}; known: {", ".join(FAMILIES)}')
    if args.shape and (args.family == 'all' or any(s not in FAMILIES[args.family].shapes for s in args.shape)):
        p.error('--shape needs one family and one of its shapes')
    if not args.list and args.print is None and not args.oofc:
        p.error('--oofc is required')
    if args.reference and not args.check_power:
        p.error('--reference only goes with --check-power')
    return args


def list_families():
    for f in FAMILIES.values():
        print(f'{f.name}: {f.summary}')
        print(f'  shapes: {", ".join(f.shapes)}')
        for check in f.power:
            print(f'  power check: build {check.buggy}; holes fixed by:')
            for fix in check.fixes:
                print(f'    {fix}')


def build_hand_back(work_dir):
    obj = os.path.join(work_dir, 'hand_back.o')
    subprocess.run([os.environ.get('CC', 'cc'), '-c', '-O1', HAND_BACK_SOURCE, '-o', obj], check=True)
    return obj


class Campaign:
    def __init__(self, args, work_dir):
        self.args = args
        self.work_dir = work_dir
        cflags = ASAN_CFLAGS if args.asan else ''
        self.oracle = Oracle(os.path.abspath(args.oofc), work_dir, cflags, run_timeout=args.run_timeout)
        self.reference = Oracle(os.path.abspath(args.reference), work_dir, cflags, run_timeout=args.run_timeout) \
            if args.reference else None
        self.hand_back = build_hand_back(work_dir)

    def judge(self, oracle, text, tag):
        src = os.path.join(self.work_dir, f'{tag}.oof')
        with open(src, 'w') as f:
            f.write(text)
        links = [self.hand_back] if any(name in text for name in HAND_BACK_FUNCTIONS) else []
        try:
            return oracle.judge(src, tag, links)
        finally:
            os.remove(src)

    def one(self, family, seed):
        text = family.generate(seed, self.args.shape)
        tag = f'{family.name}-{seed}'
        verdict = self.judge(self.oracle, text, tag)
        if verdict.is_finding and self.reference:
            # a hit of the power check only if the fixed compiler gets this program right
            if self.judge(self.reference, text, tag + '-ref').is_finding:
                verdict.detail = '(the reference compiler fails too) ' + verdict.detail
                verdict.kind = 'pre-existing'
        return family, seed, text, verdict

    def save(self, family, seed, text, verdict):
        os.makedirs(self.args.out, exist_ok=True)
        base = os.path.join(self.args.out, f'{family.name}-{seed}-{verdict.kind}')
        if self.args.reduce:
            with open(base + '.orig.oof', 'w') as f:
                f.write(text)

            def still_fails(candidate):
                return self.judge(self.oracle, candidate, f'{family.name}-{seed}-red').kind == verdict.kind
            text = reduce_lines(text, still_fails)
        with open(base + '.oof', 'w') as f:
            f.write(text)
        with open(base + '.txt', 'w') as f:
            f.write(f'family {family.name}, seed {seed}, compiler {self.oracle.oofc}\n'
                    f'verdict {verdict.kind}: {verdict.detail}\n\n'
                    f'reproduce:\n  {self.oracle.oofc} build {base}.oof -o default && ./default\n'
                    f'  {self.oracle.oofc} build --hbc=full {base}.oof -o full && ./full\n')
        return base + '.oof'

    def run(self, families):
        work = [(f, s) for f in families for s in self.args.seeds]
        counts = {f.name: collections.Counter() for f in families}
        rejects = collections.Counter()
        with ThreadPoolExecutor(self.args.jobs) as pool:
            for family, seed, text, verdict in pool.map(lambda w: self.one(*w), work):
                counts[family.name][verdict.kind] += 1
                if verdict.kind == REJECT:
                    rejects[verdict.detail.split(': ', 2)[-1][:100]] += 1
                elif verdict.is_finding:
                    path = self.save(family, seed, text, verdict) if not self.args.check_power else ''
                    print(f'[{family.name} {seed}] {verdict.kind}: {verdict.detail.splitlines()[0][:220]} {path}',
                          flush=True)
        return counts, rejects


def report(counts, rejects, families, check_power):
    kinds = list(VERDICTS) + (['pre-existing'] if any('pre-existing' in c for c in counts.values()) else [])
    print('\nfamily'.ljust(20) + ''.join(k.rjust(13) for k in kinds) + ('   hit rate' if check_power else ''))
    lost = []
    for f in families:
        c = counts[f.name]
        line = f.name.ljust(19) + ''.join(str(c[k]).rjust(13) for k in kinds)
        if check_power:
            judged = sum(c.values()) - c[REJECT]
            hits = sum(c[k] for k in c if k not in (AGREE, REJECT, 'pre-existing'))
            line += f'   {hits}/{judged} = {100 * hits / max(judged, 1):.1f} %'
            if hits == 0:
                lost.append(f.name)
        print(line)
    if rejects:
        print('\nmost frequent rejections:')
        for reason, n in rejects.most_common(5):
            print(f'  {n:5}  {reason}')
    if check_power:
        if lost:
            print(f'\nno hits for: {", ".join(lost)} (a family without hits on its buggy compiler has lost its power)')
        return 1 if lost else 0
    findings = sum(c[k] for c in counts.values() for k in c if k not in (AGREE, REJECT))
    print(f'\n{findings} finding(s)')
    rotten = [f.name for f in families if counts[f.name][REJECT] == sum(counts[f.name].values())]
    if rotten:
        print(f'the compiler rejects every program of: {", ".join(rotten)} (the generator no longer fits the language)')
    return 1 if findings or rotten else 0


def main(argv):
    args = parse_args(argv)
    if args.list:
        list_families()
        return 0
    families = list(FAMILIES.values()) if args.family == 'all' else [FAMILIES[args.family]]
    if args.print is not None:
        sys.stdout.write(families[0].generate(args.print, args.shape))
        return 0
    if args.work_dir:
        os.makedirs(args.work_dir, exist_ok=True)
        work = tempfile.TemporaryDirectory(prefix='difffuzz-', dir=args.work_dir)
    else:
        work = tempfile.TemporaryDirectory(prefix='difffuzz-')
    with work as work_dir:
        counts, rejects = Campaign(args, work_dir).run(families)
    return report(counts, rejects, families, args.check_power)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
