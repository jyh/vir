#!/usr/bin/env python3
"""reds_room.py WORK [ID...]: the controls NX1 to NX7 of PREDICTIONS-S4-DEFLATE-ROOM.md. Each is one change to a copy of the part of a file that it is
about: the generic lemmas (k7/K7/RoomRun.lean), the DEFLATE half (k7/K7/DeflateRoom.lean, from the shape of the compiled step to step_safe),
or the last section of DeflateAt.lean. The copies go into one file, each in a namespace of its own, so they need one elaboration and one turn of
the build lock (K7, the k7 project; SALTBUILD, the build wrapper). NX0 is each part unchanged: it must not fail. The DEFLATE half has two
parts, before and after the 2,048 runs; the part after them uses K7.DeflateRoom's, which the kernel has checked.
NX3, NX4 and NX6 make a statement false that the kernel decides; for NX3 and NX4 it is bits0, the 256 runs for bit 0. The kernel finds a false
equation by a slow comparison (22 GB, not finished in two minutes), so there the copy ends at that statement and has its negation, "not … = true",
which the kernel must accept.
Prints, for each, the declarations that fail, in order, and exits 1 if they are not the ones recorded below, or if the axioms of a copy's last
theorem were not printed: a copy that Lean never finished would otherwise pass for one without errors. The build's output is WORK/reds.log."""
import os, re, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
work, K7 = os.path.abspath(sys.argv[1]), os.environ['K7']
src = lambda p: open(p, encoding='utf-8').read()
cut = lambda s, a, b: s[s.index(a):s.index(b, s.index(a))]
gen, dfl, at = src(f'{here}/../k7/K7/RoomRun.lean'), src(f'{here}/../k7/K7/DeflateRoom.lean'), src(f'{here}/DeflateAt.lean')
GEN = 'open VIRC S3\n' + cut(gen, '/-- A run state holds', '\nend K7')
DFL = 'open VIRL1 VIRL2 VIRC VIRDeflate VIRDeflate.Step K5\n' + cut(dfl, '/-! ## The shape of the compiled step -/', '/-! ## The driver -/')
RUN = DFL[:DFL.index('\n')] + '\n' + DFL[DFL.index('/-- **bit_runs.**'):]       # what follows the runs
OLD = at[:at.index('#print axioms')]                              # what stood before this row, and the imports
NEW = 'set_option maxRecDepth 200000\n' + cut(at[at.index('/-! ## It never runs out of room'):], 'theorem iter_add', '\nend S4D')
def negated(part, name):
    """the part up to the theorem, then `not` of the first equation that it states"""
    i = part.index(f'theorem {name} : ')
    said = part[i + len(f'theorem {name} : '):part.index(' = true', i)]
    return part[:i] + f'theorem {name}_is_false : (!({said})) = true := by by_kernel\n'


WHOLE = [('noCall others = true ∧ S3.envM others 3 ≤ 41', 'noCall (lower2T [tcap] stepT []).1 = true ∧ S3.envM others 3 ≤ 41')]
RED = {        # the part, the change, and the declarations that failed when the results page was written
    'NX0g': (GEN, [], []), 'NX0d': (RUN, [], []), 'NX0a': (NEW, [], []),
    'NX1': (NEW, [('328 ≤ er', '320 ≤ er')], ['deflate_room']),
    'NX2': (NEW, [('192 ≤ sr', '184 ≤ sr')], ['deflate_room']),
    'NX3': (DFL, [('stepTbl 25 9 200', 'stepTbl 25 8 200')], 'bits0'),
    'NX4': (DFL, [('stepTbl 25 9 200', 'stepTbl 24 9 200')], 'bits0'),
    'NX5': (RUN, [('ti < 8 → bitsOk ti', 'ti < 7 → bitsOk ti')], ['bit_run']),
    'NX6': (DFL, WHOLE, 'others_noCall'),
    'NX7': (GEN, [('if ρ.length + kSize k + grow c ≤ E ∧ k.length ≤ F then', 'if True then')], ['safe_run']),
}
if sys.argv[2:]:
    RED = {k: v for k, v in RED.items() if k in sys.argv[2:]}
text, owner = OLD.replace('import K7.DeflateRoom\n', 'import K7.DeflateRoom\nimport K7.RoomRun\n'), []
ends = {}
for rid, (part, changes, want) in RED.items():
    for a, b in changes:
        assert part.count(a), (rid, a)
        part = part.replace(a, b)
    part = negated(part, want) if isinstance(want, str) else part
    owner.append((text.count('\n') + 1, rid))
    last = re.findall(r'^theorem (\w+)', part, flags=re.M)[-1]
    part += f'\n#print axioms {last}\n'                              # Lean got to the end of this copy: required below
    ends[rid] = last
    ns = f'S4D.{rid}' if rid in ('NX0a', 'NX1', 'NX2') else f'K7.{rid}'
    text += f'\nnamespace {ns}\n{part}\nend {ns}\n'
path = f'{work}/RoomReds.lean'
os.makedirs(work, exist_ok=True)
open(path, 'w', encoding='utf-8').write(text)
r = subprocess.run([os.environ.get('SALTBUILD', f'{K7}/../../saltbuild.sh'), path], cwd=K7, capture_output=True, text=True, errors='replace')
out = r.stdout + r.stderr
open(f'{work}/reds.log', 'w', encoding='utf-8').write(out)
lines = text.split('\n')
fails = {rid: {} for rid in RED}
for n, what in re.findall(r'RoomReds\.lean:(\d+):\d+: error[^:]*: (.*)', out):
    k = int(n)
    while k and not re.match(r'(@\[.*\] )?(theorem|def|abbrev|elab) ', lines[k - 1]):
        k -= 1
    rid = [o for a, o in owner if a <= int(n)][-1] if int(n) >= owner[0][0] else 'OLD'
    fails.setdefault(rid, {}).setdefault(lines[k - 1].split()[1], what[:110])
silent = [rid for rid, last in ends.items() if not re.search(rf"'\S*\.{rid}\.{last}' (depends on axioms|does not depend)", out)]
print('copies that Lean did not get to the end of:', silent or 'none')
ok = not silent and set(fails) == set(RED) and 'Build completed successfully' in out and 'saltbuild EXIT=' in out
for rid, (_, _, want) in RED.items():
    if rid in silent:
        print(f'{rid}: NOT REACHED')
        continue
    same = list(fails[rid]) == (want if isinstance(want, list) else [])
    ok = ok and same
    said = f"{want} is false, and the kernel accepts its negation" if isinstance(want, str) and same else f"fails in {', '.join(fails[rid]) or 'nothing'}"
    print(f'{rid}: {said}', '' if same else f'(recorded: {want})')
    for d, w in fails[rid].items():
        print(f'      {d}: {w}')
print('reds_room.py:', 'ok, as recorded;' if ok else 'NOT as recorded;', (re.findall(r'saltbuild EXIT=.*', out) or ['no EXIT line'])[-1])
sys.exit(0 if ok else 1)
