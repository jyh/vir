#!/usr/bin/env python3
"""mk_step_profile2.py — STATUS-vir row 613 (PREDICTIONS-STEP-PROFILE-2): m2's split ites, a p = 1 load and a guard decided TRUE.

usage: python3 -I tools/mk_step_profile2.py     (any cwd; writes attempts/StepProfileM2b.lean, which must not exist: opened 'x')

Every theorem under `#count_heartbeats in`, the header bf-346's (attempts/StepProfileM2.lean up to its first `#count_heartbeats`):
- r10: StepProfileM2's e10, byte-equal, renamed (the determinism control);
- f0..fK, ffull: y2R (Brownfield/S2B/SrcMv.lean) with vrunRSN unrolled k times, then `all_goals sorry`; ffull y2R verbatim;
- g0..gK, gfull: the same for y3R. K is T's arm length of the block (tools/cut_planner.py);
- z0..zN: StepProfileM2's e-cuts with `(ht0 : ¬t = 0)` replaced by `(ht0 : t = 0)` (a measurement shape, not of record);
- y0..yN, yfull: the probe's cz (attempts/SrcMvY9Probe.lean) cut the same way; yfull is cz. N is T's arm at t = 0.
Refuses (rc 2) when a shape it copies has moved.
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
P1 = os.path.join(ROOT, 'attempts', 'StepProfileM2.lean')
PROBE = os.path.join(ROOT, 'attempts', 'SrcMvY9Probe.lean')
SRCMV = os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcMv.lean')
OUT = os.path.join(ROOT, 'attempts', 'StepProfileM2b.lean')
STEP = '  any_goals (vstepRSN; try vnorm FatMv_subst)'
VN = '(try vnorm FatMv_subst)'


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


MK = load('mk_step_profile')
blocks, rename = MK.blocks, MK.rename


def refuse(msg):
    print('mk_step_profile2: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def unrolled(src, old, new, k):
    """A block lemma `intro σ hσ; refine goR n … ?_; vrunRSN FatMv_subst; <close>` cut after k steps."""
    sig_end = next(i for i, l in enumerate(src) if l.endswith(':= by'))
    body = src[sig_end + 1:]
    if body[0] != '  intro σ hσ' or not re.fullmatch(r'  refine goR \d+ rfl rfl rfl \?_; vrunRSN FatMv_subst', body[1]):
        refuse('%s is not intro + goR + vrunRSN' % old)
    return rename(src[:sig_end + 1], old, new) + [body[0], body[1].replace('vrunRSN FatMv_subst', VN)] + [STEP] * k + ['  all_goals sorry']


def main():
    CP = load('cut_planner')
    name, ll, flags, tl = [p for p in CP.PROGRAMS if p[0] == 'm2'][0]
    prog, info = CP.build(name, ll, flags, tl)[:2]
    bl = {b[0]: b for b in CP.blocks_of(prog, info)}
    K2 = max(len(st) for st, _ in CP.arms(bl[2][2]))
    K3 = max(len(st) for st, _ in CP.arms(bl[3][2]))
    t = [n for _, n in info['layout']].index('to') + 1
    N = len(CP.decided_arm(bl[9][2], {t: 0}))

    p1 = open(P1, encoding='utf-8').read().split('\n')
    first = next(i for i, l in enumerate(p1) if l == '#count_heartbeats in')
    head = p1[:first]
    if not head[0].startswith('/- A MEASUREMENT (tools/mk_step_profile.py'):
        refuse("StepProfileM2's banner moved")
    head = ['/- A MEASUREMENT (tools/mk_step_profile2.py, PREDICTIONS-STEP-PROFILE-2): heartbeats per cut, elaboration only. '
            'Not of record. -/'] + head[1:]
    pb1 = blocks(p1)
    e10 = pb1['e10']
    if e10.count(STEP) != 10:
        refuse('StepProfileM2 e10 does not hold 10 steps')
    src = blocks(open(SRCMV, encoding='utf-8').read().split('\n'))
    pr = blocks(open(PROBE, encoding='utf-8').read().split('\n'))
    cz = pr['cz']
    want_cz = ['  intro σ hσ', '  refine goRR rfl rfl ?_; unfold mvRet', '  vrunRSN FatMv_subst']
    if cz[1:4] != want_cz:
        refuse("the probe's cz is not intro + goRR + unfold + vrunRSN")

    thms = [rename(e10, 'e10', 'r10')]
    for k in range(0, K2 + 1):
        thms.append(unrolled(src['y2R'], 'y2R', 'f%d' % k, k))
    thms.append(rename(src['y2R'], 'y2R', 'ffull'))
    for k in range(0, K3 + 1):
        thms.append(unrolled(src['y3R'], 'y3R', 'g%d' % k, k))
    thms.append(rename(src['y3R'], 'y3R', 'gfull'))
    for k in range(0, N + 1):
        ek = pb1['e%d' % k] if k <= 10 else None
        if ek is None or ek.count(STEP) != k or ek[0].count('(ht0 : ¬t = 0)') != 1:
            refuse('StepProfileM2 e%d is not the k-step cut with (ht0 : ¬t = 0)' % k)
        z = rename(ek, 'e%d' % k, 'z%d' % k)
        thms.append([z[0].replace('(ht0 : ¬t = 0)', '(ht0 : t = 0)')] + z[1:])
    for k in range(0, N + 1):
        thms.append(rename(cz[:1], 'cz', 'y%d' % k) + want_cz[:2] + ['  ' + VN] + [STEP] * k + ['  all_goals sorry'])
    thms.append(rename(cz, 'cz', 'yfull'))

    txt = '\n'.join(head) + '\n'
    for th in thms:
        txt += '#count_heartbeats in\n' + '\n'.join(th) + '\n\n'
    txt += 'end\n\nend Brownfield.SRCM\n'
    with open(OUT, 'x', encoding='utf-8') as fh:
        fh.write(txt)
    print('mk_step_profile2: wrote %s: r10, f0..f%d + ffull, g0..g%d + gfull, z0..z%d, y0..y%d + yfull (%d theorems)'
          % (os.path.relpath(OUT, ROOT), K2, K3, N, N, len(thms)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
