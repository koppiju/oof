"""The differential oracle: builds a program with the default analysis and with `--hbc=full`, runs both, and
classifies the pair.

`--hbc=full` keeps every runtime check. A check the default build removed must have been proven never to fail, so
the default build must behave exactly as the full one: same output, same exit status, same failing check (kind and
location). Anything else means the default build dropped a check it could not prove.
"""
import os
import re
import resource
import subprocess
from dataclasses import dataclass, field

AGREE, MISMATCH, ASAN, TIMEOUT, REJECT, CRASH = 'agree', 'mismatch', 'asan', 'timeout', 'reject', 'crash'
VERDICTS = (AGREE, MISMATCH, ASAN, TIMEOUT, REJECT, CRASH)
# verdicts that are findings: everything except agreement and a rejection by the compiler
FINDINGS = (MISMATCH, ASAN, TIMEOUT, CRASH)

ASAN_CFLAGS = '-fsanitize=address,undefined -fno-sanitize-recover=undefined -g'
SANITIZER_RE = re.compile(r'(ERROR: AddressSanitizer: [\w-]+|ERROR: LeakSanitizer|runtime error: .*)')
PANIC_RE = re.compile(r'^panic: (.*)$', re.M)
# diagnostics of the default analysis that reject a program on which the full build fails a check at run time
REFUTATIONS = ('always fails', 'always overflows', 'divisor is always 0', 'until its future is joined')

MODES = {'default': [], 'full': ['--hbc=full']}


@dataclass
class Run:
    status: int = None
    stdout: str = ''
    panic: str = None
    location: str = None
    sanitizer: str = None
    timeout: bool = False

    @property
    def failed_check(self):
        return self.panic is not None and self.panic.startswith('runtime check')

    def behaviour(self):
        """What must be equal in both modes: output, exit status, and the failure (a check's kind letter without its
        number, which differs between the modes, and its location)."""
        panic = re.sub(r'\b([A-Z]+)\d{4}\b', r'\1', self.panic) if self.panic else None
        return self.stdout, self.status, panic, self.location

    def describe(self):
        if self.timeout:
            return 'timeout'
        return f'exit {self.status}, panic {self.panic!r} {self.location or ""}'.strip()


@dataclass
class Verdict:
    kind: str
    detail: str = ''
    runs: dict = field(default_factory=dict)

    @property
    def is_finding(self):
        return self.kind in FINDINGS


class Oracle:
    def __init__(self, oofc, work_dir, cflags='', extra_objects=(), compile_timeout=120, run_timeout=10):
        self.oofc = oofc
        self.work_dir = work_dir
        self.cflags = cflags
        self.extra_objects = extra_objects
        self.compile_timeout = compile_timeout
        self.run_timeout = run_timeout
        self.env = dict(os.environ, LC_ALL='C', RUST_BACKTRACE='0',
                        ASAN_OPTIONS='detect_stack_use_after_return=1:detect_leaks=1:abort_on_error=0',
                        UBSAN_OPTIONS='print_stacktrace=1')

    def build(self, src, exe, mode, link_objects):
        """Builds `src` into `exe`: ('ok' | 'reject' | 'crash', diagnostics)."""
        flags = ' '.join([os.environ.get('OOFC_CFLAGS', ''), self.cflags, *link_objects]).strip()
        args = [self.oofc, 'build', '--diagnostics=plain', *MODES[mode], src, '-o', exe]
        try:
            p = subprocess.run(args, capture_output=True, text=True, timeout=self.compile_timeout,
                               env=dict(self.env, OOFC_CFLAGS=flags))
        except subprocess.TimeoutExpired:
            return CRASH, f'{mode}: the compiler did not finish in {self.compile_timeout} s'
        output = p.stderr + p.stdout
        if p.returncode == 0 and os.path.exists(exe):
            return 'ok', output
        if 'panicked at' in output or p.returncode == 101:
            return CRASH, f'{mode}: {output[-1500:]}'
        return REJECT, output

    def run(self, exe):
        try:
            p = subprocess.run([exe], capture_output=True, text=True, errors='replace', env=self.env,
                               timeout=self.run_timeout, preexec_fn=no_core_dumps)
        except subprocess.TimeoutExpired:
            return Run(timeout=True)
        result = Run(status=p.returncode, stdout=p.stdout)
        m = PANIC_RE.search(p.stderr)
        if m:
            result.panic = m.group(1)
            after = p.stderr[m.end():].lstrip('\n').splitlines()
            if after and after[0].strip().startswith('at '):
                result.location = 'at ' + os.path.basename(after[0].strip()[3:])
        s = SANITIZER_RE.search(p.stderr)
        if s:
            result.sanitizer = s.group(1).strip()
        return result

    def judge(self, src, tag, link_objects=()):
        """The verdict on the program in the file `src`; `tag` names its executables in the work directory."""
        exes = {mode: os.path.join(self.work_dir, f'{tag}.{mode}') for mode in MODES}
        try:
            return self._judge(src, exes, link_objects)
        finally:
            for exe in exes.values():
                if os.path.exists(exe):
                    os.remove(exe)

    def _judge(self, src, exes, link_objects):
        built = {mode: self.build(src, exes[mode], mode, link_objects) for mode in ('full', 'default')}
        for status, output in built.values():
            if status == CRASH:
                return Verdict(CRASH, output)
        if built['full'][0] == REJECT:
            return Verdict(REJECT, 'full: ' + first_error(built['full'][1]))
        full = self.run(exes['full'])
        if built['default'][0] == REJECT:
            diagnostics = built['default'][1]
            if any(r in diagnostics for r in REFUTATIONS) and not (full.failed_check or full.timeout or full.panic):
                return Verdict(MISMATCH, 'the default build refutes a check that never fails in the full build: '
                                         + first_error(diagnostics), {'full': full})
            return Verdict(REJECT, 'default: ' + first_error(diagnostics))
        default = self.run(exes['default'])
        runs = {'default': default, 'full': full}
        sanitized = [mode for mode, r in runs.items() if r.sanitizer]
        if sanitized:
            first = runs[sanitized[0]].sanitizer
            return Verdict(ASAN, f'{"+".join(sanitized)}: {first}', runs)
        if default.timeout != full.timeout:
            return Verdict(TIMEOUT, f'default: {default.describe()}; full: {full.describe()}', runs)
        if default.timeout or default.behaviour() == full.behaviour():
            return Verdict(AGREE, '', runs)
        what = 'missed check' if full.failed_check and not default.failed_check else 'different behaviour'
        detail = f'{what}: default {default.describe()}; full {full.describe()}'
        if default.stdout != full.stdout:
            detail += f'\nstdout default: {default.stdout[-300:]!r}\nstdout full:    {full.stdout[-300:]!r}'
        return Verdict(MISMATCH, detail, runs)


def no_core_dumps():
    """Runs in the child before the program: an aborting program must not wait for a core dump to be written."""
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def first_error(diagnostics):
    for line in diagnostics.splitlines():
        if 'error' in line:
            return line.strip()[:200]
    return diagnostics.strip()[:200]
