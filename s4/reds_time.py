#!/usr/bin/env python3
"""reds_time.py WORK [ID...]: the controls TX1 to TX7 of PREDICTIONS-S4-DEFLATE-TIME.md. Each is one number changed in a copy of the part of a file that
it is about. The copies go into one file, each in a namespace of its own, so they need one elaboration and one turn of the build lock (K7, the
project that has the modules built: km/ or k7/; SALTBUILD, the build wrapper). TX0 is each part unchanged: it must not fail.
TX5 makes a statement false that the kernel decides, the 256 calls for bit 0. The kernel finds a false equation by a slow comparison, so there the
copy ends with its negation, which the kernel must accept.
Prints, for each, the declarations that fail, in order, and exits 1 if they are not the ones recorded below, or if the axioms of a copy's last
theorem were not printed: a copy that Lean never finished would otherwise pass for one without errors. The build's output is WORK/reds.log. The file ends with the S4-KM probe, and its line is printed:
it shows over which compiler the copies were made."""
import os, re, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
work, K7 = os.path.abspath(sys.argv[1]), os.environ['K7']


def part(f, a, b, opens):
    s = open(f'{here}/../k7/K7/{f}.lean', encoding='utf-8').read()
    assert s.count(a) == 1, (f, a)
    i = s.index(a)
    return f'open {opens}\n' + s[i:s.index(b, i)].rstrip() + '\n'


SIM, DEF = 'VIRC S3 X86', 'VIRL1 VIRL2 VIRC VIRDeflate VIRDeflate.Step K5'
LOOP = part('TimeSim', 'theorem loop_run_t ', '\n-- ', SIM)
ITE = part('TimeSim', 'theorem sim_ite_t ', '\n-- ', SIM)
COST = part('TimeRun', '/-- The cost of a run of such a code', '/-- **cheap_static.**', SIM)
CALL = part('DeflateTime', '/-- The run of the call for byte tb', 'theorem cost1 ', DEF)
X86 = 'set_option maxHeartbeats 1000000\n' + part('DeflateTime', 'theorem deflate_x86_time ', '\nend\n', DEF + ' S3 X86')
TURN = part('DeflateTurns', '/-- The word run of one turn', '/-! ## The prices added up -/', DEF)
PAYS = part('DeflateTurns', 'theorem pays ', '\n/-- **deflate_turns.**', DEF)
FALSE = 'theorem cost0 : bitsCost 0 = true := by by_kernel'
assert CALL.count(FALSE) == 1
RED = {        # the part, the change, and the declarations that failed when the results page was written; a string: false, its negation accepted
    'TX0a': (LOOP, [], []), 'TX0b': (ITE, [], []), 'TX0c': (COST, [], []), 'TX0d': (X86, [], []), 'TX0e': (TURN, [], []), 'TX0f': (PAYS, [], []),
    'TX1': (X86, [('n ≤ k * 4320', 'n ≤ k * 4319')], ['deflate_x86_time']),
    'TX2': (LOOP, [('m ≤ 6 * d + 2', 'm ≤ 5 * d + 2')], ['loop_run_t']),
    'TX3': (ITE, [('n ≤ ecost o + 5', 'n ≤ ecost o + 4')], ['sim_ite_t']),
    'TX4': (COST, [('max (tcost nt a)', 'min (tcost nt a)')], ['tcost_step']),
    'TX5': (CALL, [('200 3975 bitB', '200 3974 bitB'), (FALSE, 'theorem cost0_is_false : (!(bitsCost 0)) = true := by by_kernel')], 'cost0'),
    'TX6': (TURN, [('1021', '1020')], ['step_cheap_else']),
    'TX7': (PAYS, [('tsum p σ j ≤ 1035 * k', 'tsum p σ j ≤ 1034 * k')], ['pays']),
}
if sys.argv[2:]:
    RED = {k: v for k, v in RED.items() if k in sys.argv[2:]}
text, owner, ends = 'import K7.DeflateTurns\n', [], {}
for rid, (p, changes, want) in RED.items():
    for a, b in changes:
        assert p.count(a), (rid, a)
        p = p.replace(a, b)
    owner.append((text.count('\n') + 1, rid))
    ends[rid] = re.findall(r'^theorem (\w+)', p, flags=re.M)[-1]
    text += f'\nnamespace K7.{rid}\n{p}\n#print axioms {ends[rid]}\nend K7.{rid}\n'
PROBE = ('#eval show Lean.Elab.Command.CommandElabM Unit from do\n'
         '  IO.println s!"S4-KM the code form VIRC.WCode.mop is in this compiler: {(← Lean.getEnv).contains `VIRC.WCode.mop}"\n')
text += '\n' + PROBE
path = f'{work}/TimeReds.lean'
os.makedirs(work, exist_ok=True)
open(path, 'w', encoding='utf-8').write(text)
r = subprocess.run([os.environ.get('SALTBUILD', f'{K7}/../../saltbuild.sh'), path], cwd=K7, capture_output=True, text=True, errors='replace')
out = r.stdout + r.stderr
open(f'{work}/reds.log', 'w', encoding='utf-8').write(out)
lines = text.split('\n')
fails = {rid: {} for rid in RED}
for n, what in re.findall(r'TimeReds\.lean:(\d+):\d+: error[^:]*: (.*)', out):
    k = int(n)
    while k and not re.match(r'(theorem|def|abbrev) ', lines[k - 1]):
        k -= 1
    rid = ([o for a, o in owner if a <= int(n)] or ['imports'])[-1]
    fails.setdefault(rid, {}).setdefault(lines[k - 1].split()[1] if k else '?', what[:110])
silent = [rid for rid, last in ends.items() if not re.search(rf"'K7\.{rid}\.{last}' (depends on axioms|does not depend)", out)]
print('copies that Lean did not get to the end of:', silent or 'none')
ok = not silent and set(fails) == set(RED) and 'Build completed successfully' in out and 'saltbuild EXIT=' in out
for rid, (_, _, want) in RED.items():
    if rid in silent:
        print(f'{rid}: NOT REACHED')
        continue
    same = list(fails[rid]) == (want if isinstance(want, list) else [])
    ok = ok and same
    said = f'{want} is false, and the kernel accepts its negation' if isinstance(want, str) and same else f"fails in {', '.join(fails[rid]) or 'nothing'}"
    print(f'{rid}: {said}', '' if same else f'(recorded: {want})')
    for d, w in fails[rid].items():
        print(f'      {d}: {w}')
km = re.findall(r'^S4-KM .*', out, flags=re.M)
print(*(km or ['no S4-KM line']), sep='\n')
ok = ok and bool(km)
print('reds_time.py:', 'ok, as recorded;' if ok else 'NOT as recorded;', (re.findall(r'saltbuild EXIT=.*', out) or ['no EXIT line'])[-1])
sys.exit(0 if ok else 1)
