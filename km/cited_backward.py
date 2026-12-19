#!/usr/bin/env python3
"""cited_backward.py LOG...: the controls of cited_reds.py run against four cited.py that they must find wrong, so that a control is seen to fail.
- OLD, km/cited.py at 3a29c234 (master after #173): it reads no answer that is wrapped before its list, and no declaration with a modifier. The controls
  that must miss there are the wrapped answer and `noncomputable theorem` (cited.py at 3a29c234 sees rc 0 on both); the unclosed list it refuses
  too, in another way, so that control misses as well; and the answer in the form `info: FILE:L:C: ...` with a fourth axiom, which it does not read
  while another log answers the name (rc 0; added after a read of #174).
- FIRST, this km/cited.py with the lines that end a log read in the first log only: every such control on a later log must miss, and no other.
- PREV, km/cited.py at 9ce2ba77 (#174 before a read of it): it misses exactly the answer in the form `info: FILE:L:C: ...`.
- R2, km/cited.py at 0da6424e (#174's round 2): it misses exactly the answer broken after `depends on`.
OLD misses that one too (it has no count of answers at all).
Prints each verdict; exit 0 iff the misses are exactly these."""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
logs = sys.argv[1:]
assert logs, __doc__


def first_only(src):
    for a, keep in ((r"ex = re.findall(r'^saltbuild EXIT=(.*)$', text, flags=re.M)", "['0']"),
                    (r"er = re.findall(r'^saltbuild COUNTS err=(\S*) ', text, flags=re.M)", "['0']"),
                    (r"km = re.findall(r'^S4-KM .*$', text, flags=re.M)", "['S4-KM the code form VIRC.WCode.mop is in this compiler: true']")):
        assert src.count(a) == 1, a
        src = src.replace(a, f'{a} if p == sys.argv[1] else {keep}')
    return src


ENDS = ('saltbuild EXIT=1', 'saltbuild COUNTS err=7', 'S4-KM reads false', 'S4-KM line removed', 'EXIT=1 beside EXIT=0', 'err=7 beside err=0',
        'S4-KM false before true', 'S4-KM false after true')
WANT = {
    'OLD': {'the answer for K7.pays wrapped before its list', 'the answer for K7.pays with its list unclosed', 'router_back declared noncomputable, its print removed',
            'the answer for K7.pays in the form info: FILE:L:C:, with sorryAx', 'the answer for K7.pays broken after depends on, with sorryAx'},
    'FIRST': {f'{e}, log {i + 1}' for e in ENDS for i in range(1, len(logs))},
    'PREV': {'the answer for K7.pays in the form info: FILE:L:C:, with sorryAx'},
    'R2': {'the answer for K7.pays broken after depends on, with sorryAx'},
}
old = subprocess.run(['git', '-C', HERE, 'show', '3a29c234:km/cited.py'], capture_output=True, text=True, check=True).stdout
prev = subprocess.run(['git', '-C', HERE, 'show', '9ce2ba77:km/cited.py'], capture_output=True, text=True, check=True).stdout
r2 = subprocess.run(['git', '-C', HERE, 'show', '0da6424e:km/cited.py'], capture_output=True, text=True, check=True).stdout
new = open(os.path.join(HERE, 'cited.py'), encoding='utf-8').read()
good = True
with tempfile.TemporaryDirectory() as d:
    for name, src in (('OLD', old), ('FIRST', first_only(new)), ('PREV', prev), ('R2', r2)):
        path = os.path.join(d, f'cited-{name}.py')
        open(path, 'w', encoding='utf-8').write(src)
        r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'cited_reds.py'), *logs], capture_output=True, text=True,
                           env={**os.environ, 'CITED': path})
        miss = {m for m in re.findall(r'^MISS (.*?): want', r.stdout, flags=re.M)}
        same = miss == WANT[name] and r.returncode == 1
        good &= same
        print(f'{name}: {r.stdout.strip().splitlines()[-1]}; rc {r.returncode}; the misses are {"those expected" if same else "NOT those expected"}')
        for m in sorted(miss | WANT[name]):
            print(f'   {"miss" if m in miss else "    "} {"expected" if m in WANT[name] else "NOT EXPECTED"}: {m}')
print('cited_backward:', 'ok' if good else 'NOT OK')
sys.exit(0 if good else 1)
