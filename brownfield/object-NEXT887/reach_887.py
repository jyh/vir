"""STATUS-vir row 887: T's MEASURED reach on each survey object.
usage: python3 -I reach_887.py <brownfield dir> <file.ll> ...
Modes: D16 = t_modes.py's 16 (poison, layer, nodefault) x movechk; REC = every distinct flag set a program of record uses
(tools/cut_planner.py PROGRAMS + EXTRA), `--one-region` re-aimed at the object's OWN pointer parameters (every base, the
others shared) since a record spec names musl's; WIDE = every no-argument opt-in rule on at once, with and without
--frame-cap, and with each one-region spec. Prints each mode's verdict and, for a refusal, T's message and the llvm2s1.py line
that raised it (the innermost frame of the Reject's traceback in that file)."""
import importlib.util
import itertools
import os
import re
import sys
import traceback

B = os.path.abspath(sys.argv[1])   # absolute: cut_planner's import below changes the working directory
TP = os.path.join(B, 'tools', 'llvm2s1.py')


def load(name, path):
    sys.path.insert(0, os.path.dirname(path))
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


T = load('T', TP)
cwd = os.getcwd()
os.chdir(B)   # cut_planner reads relative paths at import time, if any
CP = load('cut_planner', os.path.join(B, 'tools', 'cut_planner.py'))
os.chdir(cwd)
rec = {}
for e in list(CP.PROGRAMS) + list(CP.EXTRA):
    name, flags = e[0], dict(e[2])
    key = tuple(sorted(flags.items()))
    rec.setdefault(key, []).append(name)
WIDE = dict(layer=True, nodefault=True, capvar=True, movechk=True, poison_join=True, heapcap=True, outtag=True, gepchain=True,
            retheap=True, ptreq=True, intphi=True, liveload=True)


def ptr_params(ll):
    m = re.search(r'^define [^@]*@[\w.]+\((.*)\)', ll, re.M)
    out = []
    for a in (m.group(1).split(',') if m and m.group(1).strip() else []):
        mm = re.search(r'^\s*ptr\b.*%([\w.]+)\s*$', a)
        if mm:
            out.append(mm.group(1))
    return out


def one_region_specs(pp):
    """every base among the pointer parameters, with every non-empty subset of the others shared (in parameter order)"""
    out = []
    for b in pp:
        rest = [x for x in pp if x != b]
        for k in range(1, len(rest) + 1):
            out += [f'{b}:{",".join(c)}' for c in itertools.combinations(rest, k)]
    return out


def run(ll, kw):
    try:
        T.translate(ll, **kw)
        return 'ACCEPTED', None
    except T.Reject as e:
        ln = [f.lineno for f in traceback.extract_tb(e.__traceback__) if os.path.abspath(f.filename) == os.path.abspath(TP)]
        return 'REJECTED: ' + str(e)[:160], (ln[-1] if ln else None)
    except Exception as e:   # a crash inside T is a finding, never a refusal
        ln = [f.lineno for f in traceback.extract_tb(e.__traceback__) if os.path.abspath(f.filename) == os.path.abspath(TP)]
        return f'T CRASH {type(e).__name__}: {str(e)[:120]}', (ln[-1] if ln else None)


for path in sys.argv[2:]:
    ll = open(path, encoding='utf-8').read()
    pp = ptr_params(ll)
    print(f'=== {os.path.basename(path)}  defines={len(re.findall(r"^define ", ll, re.M))}  pointer params={pp}')
    modes = []
    for mc in (False, True):
        for po, la, nd in itertools.product((False, True), repeat=3):
            modes.append(('D16', f'poison={po} layer={la} nodefault={nd} movechk={mc}',
                          dict(poison=po, layer=la, nodefault=nd, movechk=mc)))
    for key, names in rec.items():
        f = dict(key)
        if 'oneregion' in f:
            for s in one_region_specs(pp) or [None]:
                g = dict(f)
                if s is None:
                    g.pop('oneregion')
                else:
                    g['oneregion'] = s
                modes.append(('REC', f'{"+".join(names)} {"one-region " + s if s else "(one-region dropped: <2 ptr params)"}', g))
        else:
            modes.append(('REC', '+'.join(names), f))
    for fc in (False, True):
        for s in [None] + one_region_specs(pp):
            g = dict(WIDE, framecap=fc)
            if s:
                g['oneregion'] = s
            modes.append(('WIDE', f'framecap={fc} one-region={s}', g))
    tally, why = {}, {}
    for grp, label, kw in modes:
        v, ln = run(ll, kw)
        ok = v == 'ACCEPTED'
        a, n = tally.get(grp, (0, 0))
        tally[grp] = (a + (1 if ok else 0), n + 1)
        if not ok:
            why.setdefault((v, ln), []).append(f'{grp}:{label}')
        else:
            why.setdefault(('ACCEPTED', None), []).append(f'{grp}:{label}')
    print('  ' + '  '.join(f'{g} {a}/{n}' for g, (a, n) in tally.items()))
    for (v, ln), ms in sorted(why.items(), key=lambda kv: -len(kv[1])):
        print(f'  {len(ms):3d}x  {v}  [llvm2s1.py:{ln}]' if ln else f'  {len(ms):3d}x  {v}')
        if v == 'ACCEPTED' or len(ms) <= 3:
            for m in ms[:6]:
                print(f'          {m}')
