#!/usr/bin/env python3
"""reds_at.py WORK [ID...]: the controls AM1 to AM5 of PREDICTIONS-S4-ROUTER-AT.md. Each is one change to a copy of RouterAt.lean. The
copies go into one file, each in a namespace of its own, so that the five need one elaboration and one turn of the build lock (K7, the
k7 project; SALTBUILD, the build wrapper). Prints, for each, the declarations that fail, and exits 1 if they are not the ones recorded
below. The copies have no `#eval` and no `#print axioms`. The unchanged file goes in too, as AM0: it must not fail."""
import os, re, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
src = open(f'{here}/RouterAt.lean', encoding='utf-8').read()
src = src[:src.index('#print axioms')]
head, body = src[:src.index('namespace S4At')], src[src.index('namespace S4At'):]
CLOSED = {'emit_done', 'emit_done_u'}
RED = {       # the change, and the declarations that failed when the results page was written
    'AM0': ([], set()),
    'AM1': ([('280 ≤ er', '272 ≤ er')], {'env_room'}),
    'AM2': ([('0x200200000000', '0x200100000000'), ('p = 4399120252928', f'p = {0x200100000000 // 8}')], {'layS_ok'} | CLOSED),
    'AM3': ([('1 ≤ ilen o ∧ ilen o ≤ 15', '1 ≤ ilen o ∧ True')], {'bytes_k', 'bytes_u', 'bad_fault'} | CLOSED),
    'AM4': ([('S3.Returned (layS (Ck ilen) ret0 er sr (world p c)) S3.stFault',
              'S3.Returned (layS (Ck ilen) ret0 er sr (world p c)) S3.stOvf')], {'want_fault', 'bad_fault'}),
    'AM5': ([('BitVec.ofNat 64 (region + 8 * i)', 'BitVec.ofNat 64 (region + 8 * i + 8)')], {'cellAddr_p', 'cellAt_toNat'} | CLOSED),
}
work, K7 = os.path.abspath(sys.argv[1]), os.environ['K7']
todo = ['AM0'] + (sys.argv[2:] or [r for r in RED if r != 'AM0'])
text, owner = head, []                    # owner: the first line of each copy
for rid in todo:
    s = body.replace('S4At', f'S4At{rid}').replace('kernel_rfl', f'kernel_rfl_{rid}')
    for a, b in RED[rid][0]:
        assert s.count(a), (rid, a)
        s = s.replace(a, b)
    owner.append((text.count('\n') + 1, rid))
    text += s + '\n'
path = f'{work}/RouterAtReds.lean'
os.makedirs(work, exist_ok=True)
open(path, 'w', encoding='utf-8').write(text)
r = subprocess.run([os.environ.get('SALTBUILD', f'{K7}/../../saltbuild.sh'), path], cwd=K7, capture_output=True, text=True, errors='replace')
out = r.stdout + r.stderr
lines = text.split('\n')
fails = {rid: {} for rid in todo}
for n in map(int, re.findall(r'RouterAtReds\.lean:(\d+):\d+: error', out)):
    k = n
    while not re.match(r'(theorem|def|abbrev|elab) ', lines[k - 1]):
        k -= 1
    rid = [x for first, x in owner if first <= n][-1]
    fails[rid].setdefault(lines[k - 1].split()[1], []).append(lines[n - 1].strip()[:70])
ends = re.findall(r'saltbuild EXIT=\d+', out)
good = bool(ends)
for rid in todo:
    same = set(fails[rid]) == RED[rid][1]
    good &= same
    print(f'{rid} {"as recorded" if same else "NOT AS RECORDED"}: ' + ('; '.join(f'{d} ({v[0]})' for d, v in fails[rid].items()) or 'no error'))
print(f'AT-REDS-END {"ok" if good else "NOT OK"} ({ends[-1] if ends else "no EXIT line"})')
sys.exit(0 if good else 1)
