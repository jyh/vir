#!/usr/bin/env python3
"""cares_whole_s3_census.py — STATUS-vir row 792 S3 (no Lean): per block of the whole's hardened term that no proof covers yet
(b0–b18, b46–b53), the SHAPES a value proof must step, each classed by whether a stepper rule exists for it:
- store/load by REGION (the TWV order name 1, call 2, bufp 3, buflenp 4): existing ldL (1), ldM/stM (2), st3 (3), st4 (4)
  (Brownfield/S2B/StepW.lean); a load from a cell (3, 4) has NO rule;
- `pzj` (T's --poison-join: `letE (ite (0 ≤ raw ≤ 255) (ret 0) …)`): letIteT_rule (true arm, needs the byte fact);
- `gc` (T's --gep-chain probe: `letE (ite (o' = 0) (ret 0) (… load (cap, o' - 1) …))`): its test is FALSE whenever the moved
  offset is not 0, and NO rule steps the else arm under a letE;
- `mc` (T's --movechk probe, a TOP-LEVEL `ite (o' = 0) A (load (cap, o' − 1); A)`): ite_true/ite_false by omega, existing;
- value branches (a top-level `ite` on a computed Boolean) and the jumps.
The term is cut_planner.EXTRA's `cares_whole_j`, refused unless T regenerates its TL file. Prints one row per block and the totals.
usage: python3 -I tools/cares_whole_s3_census.py   (any cwd)"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REGION = {'name': 1, 'call': 2, 'bufp': 3, 'buflenp': 4}
BLOCKS = list(range(0, 19)) + list(range(46, 54))


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def main():
    CP = load('cut_planner')
    name, ll, flags, tl = [p for p in CP.EXTRA if p[0] == 'cares_whole_j'][0]
    prog, info, same, *_ = CP.build(name, ll, flags, tl)
    if not same:
        sys.exit('REFUSED: T does not regenerate %s' % tl)
    names = ['tag'] + [n for _, n in info['layout']]

    def slot(o):
        if isinstance(o, tuple) and o and o[0] == 'fst':
            k, e = 0, o[1]
            while isinstance(e, tuple) and e[0] == 'snd':
                k, e = k + 1, e[1]
            if e == ('var', 'x'):
                return names[k]
        return None

    def classify(body):
        c = {'st': {}, 'ld': {}, 'pzj': 0, 'gc': 0, 'sel': 0, 'mc': 0, 'vbr': 0, 'jumps': set()}

        def walk(o, env, under_gc=False):
            if isinstance(o, tuple) and o:
                if o[0] == 'letE':
                    bound = o[1]
                    if isinstance(bound, tuple) and bound[0] == 'ret' and slot(bound[1]):
                        env = dict(env)
                        env[o[2]] = slot(bound[1])
                    elif isinstance(bound, tuple) and bound[0] == 'ite':
                        nm = o[2] if isinstance(o[2], str) else ''
                        if nm.startswith('pzj_'):
                            c['pzj'] += 1
                        elif nm.startswith('pj_'):
                            c['gc'] += 1
                        else:
                            # a VALUE select (LLVM `select`): an ite on a computed Boolean whose arms are rets. The first
                            # run of this census (748933d) lumped these with the probes and counted none (b4 and b52 hold
                            # two each): a needle defect, found at S3b's design
                            c['sel'] += 1
                        walk(bound, env, True)          # the probe arms are counted as probes, not as region ops
                        walk(o[3], env)
                        return
                    walk(bound, env, under_gc)
                    walk(o[3], env, under_gc)
                    return
                if o[0] == 'letOp' and o[1] in ('load', 'store'):
                    a = o[2][0]
                    cap = env.get(a[1]) if a[0] == 'var' else None
                    if not under_gc:
                        key = 'st' if o[1] == 'store' else 'ld'
                        r = REGION.get(cap, '?')
                        c[key][r] = c[key].get(r, 0) + 1
                    walk(o[4], env, under_gc)
                    return
                if o[0] == 'ite' and not under_gc:
                    t = o[1]
                    if (isinstance(t, tuple) and t[0] == 'prim' and t[1] == 'eq' and isinstance(t[2], list)
                            and t[2][1] == ('int', 0)):
                        c['mc'] += 1
                    else:
                        c['vbr'] += 1
                if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1][0] == 'int':
                    c['jumps'].add(o[2][1][1])
                for x in o:
                    walk(x, env, under_gc)
            elif isinstance(o, list):
                for x in o:
                    walk(x, env, under_gc)
        walk(body, {})
        return c

    bl = {k: (lab, b) for k, lab, b in CP.blocks_of(prog, info, nodefault=True)}
    tot = {'pzj': 0, 'gc': 0, 'sel': 0, 'mc': 0, 'vbr': 0, 'cell_ld': 0}
    print('block label            stores-by-region   loads-by-region  pzj  gc sel  mc  vbr  jumps   NO-RULE (at 748933d)')
    for k in BLOCKS:
        lab, b = bl[k]
        c = classify(b)
        norule = []
        if c['gc']:
            norule.append('gc×%d' % c['gc'])
        if c['sel']:
            norule.append('sel×%d' % c['sel'])
        cl = sum(v for r, v in c['ld'].items() if r in (3, 4, '?'))
        if cl:
            norule.append('cell/unknown load×%d' % cl)
        if c['st'].get('?'):
            norule.append('unknown store×%d' % c['st']['?'])
        for key in ('pzj', 'gc', 'sel', 'mc', 'vbr'):
            tot[key] += c[key]
        tot['cell_ld'] += cl
        print('b%-4d %-18s %-18s %-16s %3d %3d %3d %3d %4d  %-7s %s' % (
            k, lab, dict(sorted(c['st'].items(), key=str)), dict(sorted(c['ld'].items(), key=str)), c['pzj'], c['gc'],
            c['sel'], c['mc'], c['vbr'], sorted(c['jumps']), ', '.join(norule) or '-'))
    print('TOTAL over %d blocks: pzj %d (letIteT, a byte fact each), gc %d (no rule at 748933d; letIteF since S3a), '
          'sel %d (value selects: NO RULE), mc %d (ite by omega), value branches %d, cell or unknown loads %d' % (
              len(BLOCKS), tot['pzj'], tot['gc'], tot['sel'], tot['mc'], tot['vbr'], tot['cell_ld']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
