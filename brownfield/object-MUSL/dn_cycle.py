"""row 839 (PRICE-MUSL-DN-0B): is each HANG of the native census a CYCLE of T's term, i.e. a repeated configuration?

usage (from brownfield/): python3 -I object-MUSL/dn_cycle.py T.py BUILD_DIR VERSIONS [--mutant-nohook]
  T.py      the translator (tools/llvm2s1.py); it is loaded as text and ONE line is inserted (refused unless exactly one site
            matches): at interp's `app`, after the callee and argument are evaluated, a hook sees the configuration
  BUILD_DIR outside the tree; dn_census.py's build() writes the native binary there (as dn_t_agree.py)
  VERSIONS  v1 | v2 | v1,v2
  --mutant-nohook  the control: the hook records nothing, so no case can read CYCLE (each native HANG then fails the check)
The cases and the native runner are dn_census.py's (TARGETED, then the POPULATION), IMPORTED; the term is the stage-0a mode
(RESULTS-DN-0A): the c-ares whole's intake (read from cut_planner) + --one-region base:end,src --ptr-eq --int-phi --live-load;
the store as dn_t_agree.py's. At each `app` the interpreter's next state is ('run', callee body, [arg, callee], k): it is fixed
by (callee, arg, H, R, k). A case reads CYCLE when that key repeats: the run from there is periodic and never reaches `done` or
a fault. Printed per CYCLE: the step of the first visit, the step of the repeat, the period in apps and in steps.
Outcomes: CYCLE · DONE · STUCK · FUEL (no repeat within the fuel, 400000 steps). rc 1 if a native HANG is not CYCLE, or a
case that is not a native HANG reads CYCLE.
LIMIT: a cycle of T's PYTHON interpreter on T's term. Lean's run₂ on the lifted term is a different function; a cycle there is
the stage's own measurement. The key holds the whole heap, so a cycle that writes is caught only if it writes the same bytes.
"""
import importlib.util
import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
FUEL = 400000
MSG0, DEST0 = 1000, 100000
SITE = "            f, x = ev(c[1], rho), ev(c[2], rho)"


def load(path, name, argv=None):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    old = sys.argv
    if argv is not None:
        sys.argv = argv
    try:
        spec.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


def hooked_T(path):
    src = open(path, encoding='utf-8').read().split('\n')
    hits = [i for i, l in enumerate(src) if l == SITE]
    if len(hits) != 1:
        sys.exit('REFUSED: the app site matches %d lines of %s, not 1' % (len(hits), path))
    src.insert(hits[0] + 1, '            _CYCLE_HOOK(f, x, H, R, k, step)')
    T = types.ModuleType('T_hooked')
    T.__dict__['_CYCLE_HOOK'] = lambda *a: None
    exec(compile('\n'.join(src), os.path.basename(path) + ' (+1 hook line)', 'exec'), T.__dict__)
    return T


class Seen(Exception):
    pass


def fz(v):
    """A value, frozen: a code value by (rec, names, the IDENTITY of its body); everything else structurally. The term's AST
    nodes live for the whole run, so identity is stable; two equal bodies at different nodes read as different (a missed
    cycle reads FUEL, never a false CYCLE)."""
    if isinstance(v, tuple) and v and v[0] == 'code':
        return ('code', v[1], tuple(v[2]), id(v[3]))
    if isinstance(v, (tuple, list)):
        return tuple(fz(e) for e in v)
    return v


def fz_k(k):
    """The continuation: each frame (name, rho, code) with its code by identity."""
    return tuple((fr[0], tuple((nm, fz(x)) for nm, x in fr[1]), id(fr[2])) for fr in k)


def run_case(T, prog, msg, src, space, nohook):
    cap = max(space, 0)
    H = {MSG0 + i: b for i, b in enumerate(msg)}
    H.update({DEST0 + j: 0xAA for j in range(cap)})
    seen, napp = {}, [0]

    def hook(f, x, H_, R_, k, step):
        key = (fz(f), fz(x), tuple(sorted(H_.items())), tuple(sorted(R_.items())), fz_k(k))
        if key in seen:
            raise Seen((seen[key][0], step, napp[0] - seen[key][1], step - seen[key][0]))
        seen[key] = (step, napp[0])
        napp[0] += 1

    T.__dict__['_CYCLE_HOOK'] = (lambda *a: None) if nohook else hook
    try:
        r = T.interp(prog, {'base': ('cap', MSG0), 'end': len(msg), 'src': src, 'dest': ('cap', DEST0), 'space': space},
                     {'H': H, 'R': {MSG0: len(msg), DEST0: cap}}, fuel=FUEL)
    except Seen as e:
        return ('CYCLE',) + e.args[0]
    return ({'done': 'DONE', 'stuck': 'STUCK', 'fuel': 'FUEL'}[r[0]],)


def main():
    nohook = '--mutant-nohook' in sys.argv[4:]
    T = hooked_T(sys.argv[1])
    CP = load(os.path.join(os.path.dirname(HERE), 'tools', 'cut_planner.py'), 'cut_planner')
    hard = [p for p in CP.EXTRA if p[0] == 'cares_whole_j'][0][2]
    dnc = load(os.path.join(HERE, 'dn_census.py'), 'dn_census', ['dn_census.py', sys.argv[2]])
    dnc.build()
    files = {'v1': 'dn_expand.O0.ll', 'v2': 'dn_expand_fixed.O0.ll'}
    cases = list(dnc.TARGETED) + dnc.population()
    print('dn_cycle: T = %s (+1 hook line%s); mode {%s} + one-region base:end,src, ptr-eq, int-phi, live-load; fuel %d; %d cases'
          % (os.path.basename(sys.argv[1]), '; CONTROL: the hook records NOTHING' if nohook else '',
             ', '.join(k for k, v in hard.items() if v), FUEL, len(cases)))
    bad = 0
    for rel in sys.argv[3].split(','):
        prog, info, _ = T.translate(open(os.path.join(HERE, files[rel])).read(), oneregion='base:end,src', ptreq=True,
                                    intphi=True, liveload=True, **hard)
        counts, periods, miss = {}, {}, 0
        for name, msg, src, space in cases:
            nat = dnc.run(rel, msg, src, space)
            out = run_case(T, prog, msg, src, space, nohook)
            counts[(nat[0], out[0])] = counts.get((nat[0], out[0]), 0) + 1
            if (nat[0] == 'HANG') != (out[0] == 'CYCLE'):
                miss += 1
                print('  MISMATCH %s %s src=%d space=%d: native %s, T %s' % (rel, name, src, space, nat[0], out[0]))
            if out[0] == 'CYCLE':
                periods[(out[3], out[4])] = periods.get((out[3], out[4]), 0) + 1
                print('  CYCLE %s %s src=%d space=%d: first visit at step %d, repeated at step %d; period %d apps, %d steps'
                      % (rel, name, src, space, out[1], out[2], out[3], out[4]))
        bad += miss
        print('dn_cycle %s (%s): native/T %s; mismatches %d; periods (apps, steps): %s'
              % (rel, files[rel], ' · '.join('%s/%s %d' % (a, b, n) for (a, b), n in sorted(counts.items())), miss,
                 ', '.join('%s x%d' % kv for kv in sorted(periods.items())) or 'none'))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
