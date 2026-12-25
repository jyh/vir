#!/usr/bin/env python3
"""mk_step_profile.py — STATUS-vir row 611 (PREDICTIONS-STEP-PROFILE): a per-step heartbeat profile of m2's stage 3, a MEASUREMENT.

usage: python3 -I tools/mk_step_profile.py     (any cwd; writes attempts/StepProfileM2.lean, which must not exist: opened 'x')

Writes, every theorem under `#count_heartbeats in`:
- e0 … e10: y9R's `t ≠ 0` arm cut after k steps. e1 … e10 are the committed probe's c1 … c10 (attempts/SrcMvY9Probe.lean, at
  the sha bf-330's log names), bodies byte-equal, renamed; e0 is c1 without its one step. efull is the probe's cfull.
- d0 … dK: y8R (Brownfield/S2B/SrcMv.lean) with `vrunRSN FatMv_subst` unrolled: `(try vnorm FatMv_subst)` then k copies of the
  macro's step, then `all_goals sorry`. K is T's longest arm of m2 b8 (tools/cut_planner.py). dfull is y8R verbatim.
The header is the probe's up to its first theorem, plus `import Mathlib.Util.CountHeartbeats`, `set_option Elab.async false`
(else a reading is the header only) and `set_option debug.skipKernelTC true` (elaboration alone; unsound, attempts/ only).
Refuses (rc 2) when a shape it copies has moved: the probe's cuts, y8R's three lines, or vrunRSN's macro text.
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PROBE = os.path.join(ROOT, 'attempts', 'SrcMvY9Probe.lean')
SRCMV = os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcMv.lean')
SRCRN = os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcRN.lean')
OUT = os.path.join(ROOT, 'attempts', 'StepProfileM2.lean')
Y8_BODY = ['  intro σ hσ', '  refine goR 8 rfl rfl rfl ?_; vrunRSN FatMv_subst', '  exact jR (H1 (by omega) _ (by assumption)) rfl rfl']


def refuse(msg):
    print('mk_step_profile: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def blocks(lines):
    """name → the theorem's lines, from its `theorem` line to the line before the next blank line."""
    out = {}
    for i, l in enumerate(lines):
        m = re.match(r'theorem (\S+) ', l)
        if m:
            j = i
            while j < len(lines) and lines[j].strip():
                j += 1
            out[m.group(1)] = lines[i:j]
    return out


def rename(blk, old, new):
    head = blk[0]
    if not head.startswith('theorem %s ' % old):
        refuse('rename: %r does not open theorem %s' % (head[:40], old))
    return ['theorem %s ' % new + head[len('theorem %s ' % old):]] + blk[1:]


def main():
    spec = importlib.util.spec_from_file_location('cut_planner', os.path.join(HERE, 'cut_planner.py'))
    CP = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(CP)
    k_cross, maxcut, _ = CP.crossing()      # refuses unless the probe file is at the sha bf-330 built
    name, ll, flags, tl = [p for p in CP.PROGRAMS if p[0] == 'm2'][0]
    prog, info = CP.build(name, ll, flags, tl)[:2]
    b8 = [b for b in CP.blocks_of(prog, info) if b[0] == 8][0]
    K = max(len(st) for st, _ in CP.arms(b8[2]))

    macro = open(SRCRN, encoding='utf-8').read()
    if '`(tactic| ((try vnorm $h); repeat (any_goals (vstepRSN; try vnorm $h))))' not in macro:
        refuse("vrunRSN's macro text moved (SrcRN.lean)")
    STEP = '  any_goals (vstepRSN; try vnorm FatMv_subst)'
    VN = '(try vnorm FatMv_subst)'

    plines = open(PROBE, encoding='utf-8').read().split('\n')
    pb = blocks(plines)
    c1 = pb['c1']
    if c1.count(STEP) != 1:
        refuse('the probe c1 does not hold exactly one step')
    base = [l for l in c1 if l != STEP]
    for k in range(1, maxcut + 1):
        ck = pb['c%d' % k]
        if ck.count(STEP) != k or [l for l in ck if l != STEP][1:] != base[1:]:
            refuse('the probe c%d is not c1 with %d steps' % (k, k))
    first = next(i for i, l in enumerate(plines) if l.startswith('theorem c1 '))
    head = plines[:first]
    last_imp = max(i for i, l in enumerate(head) if l.startswith('import '))
    head = (head[:last_imp + 1] + ['import Mathlib.Util.CountHeartbeats', '', 'set_option Elab.async false',
                                   'set_option debug.skipKernelTC true'] + head[last_imp + 1:])

    slines = open(SRCMV, encoding='utf-8').read().split('\n')
    y8 = blocks(slines)['y8R']
    sig_end = next(i for i, l in enumerate(y8) if l.endswith(':= by'))
    if y8[sig_end + 1:] != Y8_BODY:
        refuse("y8R's body is not the three lines this profile unrolls")
    if '  ' + VN not in c1:
        refuse('the probe c1 does not open its walk with %s, as vrunRSN does' % VN)
    if not head[0].startswith('/- A MEASUREMENT'):
        refuse("the probe's first line is not its measurement banner")
    head = head[1:]

    thms = []
    thms.append(rename(base, 'c1', 'e0'))
    for k in range(1, maxcut + 1):
        thms.append(rename(pb['c%d' % k], 'c%d' % k, 'e%d' % k))
    thms.append(rename(pb['cfull'], 'cfull', 'efull'))
    sig = rename(y8[:sig_end + 1], 'y8R', 'D')
    for k in range(0, K + 1):
        thms.append(rename(sig, 'D', 'd%d' % k) + [Y8_BODY[0], '  refine goR 8 rfl rfl rfl ?_; ' + VN] + [STEP] * k
                    + ['  all_goals sorry'])
    thms.append(rename(y8, 'y8R', 'dfull'))

    txt = '\n'.join(['/- A MEASUREMENT (tools/mk_step_profile.py, PREDICTIONS-STEP-PROFILE): heartbeats per cut, elaboration only. '
                     'Not of record. -/'] + head) + '\n'
    for t in thms:
        txt += '#count_heartbeats in\n' + '\n'.join(t) + '\n\n'
    txt += 'end\n\nend Brownfield.SRCM\n'
    with open(OUT, 'x', encoding='utf-8') as fh:
        fh.write(txt)
    print('mk_step_profile: wrote %s: e0..e%d + efull (crossing c%d), d0..d%d + dfull (m2 b8 longest arm %d)'
          % (os.path.relpath(OUT, ROOT), maxcut, k_cross, K, K))
    return 0


if __name__ == '__main__':
    sys.exit(main())
