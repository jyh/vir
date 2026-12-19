#!/usr/bin/env python3
"""reds_time.py WORK [ID...]: the controls TX1 to TX7 of PREDICTIONS-S4-DEFLATE-TIME.md. Each is one number changed in a copy of the part of a file that
it is about. The copies go into one file, each in a namespace of its own, so they need one elaboration and one turn of the build lock (K7, the
project that has the modules built: km/ or k7/; SALTBUILD, the build wrapper). TX0a to TX0g are the seven parts unchanged: they must not fail.
TX5 makes a statement false that the kernel decides, the 256 calls for bit 0. The kernel finds a false equation by a slow comparison, so there the
copy ends with its negation, which the kernel must accept.
Prints, for each, the declarations that fail, in order, and exits 1 if they are not the ones recorded below, or if the axioms of a copy's last
theorem were not printed: a copy that Lean never finished would otherwise pass for one without errors. The build's output is WORK/reds.log. The file ends with the S4-KM probe, and its line is printed:
it shows over which compiler the copies were made.
It also exits 1 (a second read of #173) if the last theorem of a copy that must not fail, TX5's negation among them, has an axiom outside propext,
Classical.choice and Quot.sound; if any declaration uses `sorry`; or if the build's one exit line is not `saltbuild EXIT=1` when a copy must fail, or
`saltbuild EXIT=0` when none must. It does not read what an error says. An ID that is not a control is refused, exit 2.
s4/reds_checks.py tries these refusals with a stand-in for the build."""
import os, re, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))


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
    'TX0g': (CALL, [], []),        # CALL unchanged, added after a second read of #173 found it missing
    'TX1': (X86, [('n ≤ k * 4320', 'n ≤ k * 4319')], ['deflate_x86_time']),
    'TX2': (LOOP, [('m ≤ 6 * d + 2', 'm ≤ 5 * d + 2')], ['loop_run_t']),
    'TX3': (ITE, [('n ≤ ecost o + 5', 'n ≤ ecost o + 4')], ['sim_ite_t']),
    'TX4': (COST, [('max (tcost nt a)', 'min (tcost nt a)')], ['tcost_step']),
    'TX5': (CALL, [('200 3975 bitB', '200 3974 bitB'), (FALSE, 'theorem cost0_is_false : (!(bitsCost 0)) = true := by by_kernel')], 'cost0'),
    'TX6': (TURN, [('1021', '1020')], ['step_cheap_else']),
    'TX7': (PAYS, [('tsum p σ j ≤ 1035 * k', 'tsum p σ j ≤ 1034 * k')], ['pays']),
}
THREE = {'propext', 'Classical.choice', 'Quot.sound'}
PROBE = ('#eval show Lean.Elab.Command.CommandElabM Unit from do\n'
         '  IO.println s!"S4-KM the code form VIRC.WCode.mop is in this compiler: {(← Lean.getEnv).contains `VIRC.WCode.mop}"\n')


def main():
    work, K7 = os.path.abspath(sys.argv[1]), os.environ['K7']
    red = RED
    if sys.argv[2:]:
        if set(sys.argv[2:]) - set(RED):
            print('not a control:', *sorted(set(sys.argv[2:]) - set(RED)))
            sys.exit(2)
        red = {k: v for k, v in RED.items() if k in sys.argv[2:]}
    text, owner, ends = 'import K7.DeflateTurns\n', [], {}
    for rid, (p, changes, want) in red.items():
        for a, b in changes:
            assert p.count(a), (rid, a)
            p = p.replace(a, b)
        owner.append((text.count('\n') + 1, rid))
        ends[rid] = re.findall(r'^theorem (\w+)', p, flags=re.M)[-1]
        text += f'\nnamespace K7.{rid}\n{p}\n#print axioms {ends[rid]}\nend K7.{rid}\n'
    text += '\n' + PROBE
    path = f'{work}/TimeReds.lean'
    os.makedirs(work, exist_ok=True)
    open(path, 'w', encoding='utf-8').write(text)
    r = subprocess.run([os.environ.get('SALTBUILD', f'{K7}/../../saltbuild.sh'), path], cwd=K7, capture_output=True, text=True, errors='replace')
    out = r.stdout + r.stderr
    open(f'{work}/reds.log', 'w', encoding='utf-8').write(out)
    lines = text.split('\n')
    fails = {rid: {} for rid in red}
    for n, what in re.findall(r'TimeReds\.lean:(\d+):\d+: error[^:]*: (.*)', out):
        k = int(n)
        while k and not re.match(r'(theorem|def|abbrev) ', lines[k - 1]):
            k -= 1
        rid = ([o for a, o in owner if a <= int(n)] or ['imports'])[-1]
        fails.setdefault(rid, {}).setdefault(lines[k - 1].split()[1] if k else '?', what[:110])
    axioms = {}
    for rid, last in ends.items():
        m = re.search(rf"^'K7\.{rid}\.{last}' (depends on axioms: \[([^\]\['`]*)\]|does not depend on any axioms$)", out, flags=re.M)
        if m:
            axioms[rid] = set(filter(None, re.split(r',\s*', m[2] or '')))
    silent = [rid for rid in ends if rid not in axioms]
    print('copies that Lean did not get to the end of:', silent or 'none')
    green = [rid for rid, (_, _, want) in red.items() if not isinstance(want, list) or not want]
    extra = {rid: sorted(axioms[rid] - THREE) for rid in green if rid in axioms and axioms[rid] - THREE}
    sorry = re.findall(r"TimeReds\.lean:(\d+):\d+: warning: declaration uses 'sorry'", out)
    exits = re.findall(r'^saltbuild EXIT=(\S*)', out, flags=re.M)
    want_exit = '1' if any(isinstance(w, list) and w for _, _, w in red.values()) else '0'
    ok = not silent and set(fails) == set(red) and 'Build completed successfully' in out and exits == [want_exit] and not extra and not sorry
    for rid, (_, _, want) in red.items():
        if rid in silent:
            print(f'{rid}: NOT REACHED')
            continue
        same = list(fails[rid]) == (want if isinstance(want, list) else [])
        ok = ok and same
        said = f'{want} is false, and the kernel accepts its negation' if isinstance(want, str) and same else f"fails in {', '.join(fails[rid]) or 'nothing'}"
        print(f'{rid}: {said}', '' if same else f'(recorded: {want})', f'; {ends[rid]}: axioms {sorted(axioms[rid])}' if rid in green else '')
        for d, w in fails[rid].items():
            print(f'      {d}: {w}')
    for what, xs in (('copies that must not fail whose last theorem has an axiom outside the three', [f'{r}: {a}' for r, a in extra.items()]),
                     ("declarations that use 'sorry', at lines", sorry)):
        if xs:
            print(f'{what}:', *xs, sep='\n      ')
    km = re.findall(r'^S4-KM .*', out, flags=re.M)
    print(*(km or ['no S4-KM line']), sep='\n')
    ok = ok and bool(km)
    print('reds_time.py:', 'ok, as recorded;' if ok else 'NOT as recorded;', f'exit lines {exits or "none"}, wanted [{want_exit}]')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
