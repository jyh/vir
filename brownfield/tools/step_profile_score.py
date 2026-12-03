#!/usr/bin/env python3
"""step_profile_score.py — STATUS-vir row 611: score PREDICTIONS-STEP-PROFILE from the audit's log, written BEFORE the build.

usage: python3 -I tools/step_profile_score.py LOG     (any cwd; the attempt is attempts/StepProfileM2.lean)

Reads every reading through tools/hb_table.py (which refuses unless each `#count_heartbeats in` has exactly one), keys it by the
declaration's name (e0 … e10, efull, d0 … dK, dfull), prints both series with their increments, and the verdict of SP1–SP5 by the
pin's own thresholds (BUDGET 200000, the maxHeartbeats default these files build under; the units are hb_table's).
Refuses (rc 2) on a missing name or a log whose last `saltbuild EXIT=` line is absent.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ATT = os.path.join(ROOT, 'attempts', 'StepProfileM2.lean')
BUDGET = 200000
NESTED = {6, 8, 10}   # the pin's SP5 set: the steps whose operand holds add[add[x.3, (1,)], (-1,)] (cut_planner's arm listing)


def refuse(msg):
    print('step_profile_score: REFUSED, ' + msg)
    sys.exit(2)


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    log = argv[1]
    exits = [l.strip() for l in open(log, encoding='utf-8', errors='replace') if l.startswith('saltbuild EXIT=')]
    if not exits:
        refuse('the log has no saltbuild EXIT= line (the run did not finish)')
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'hb_table.py'), ATT, log], capture_output=True, text=True)
    if r.returncode != 0:
        refuse('hb_table rc %d: %s' % (r.returncode, r.stderr.strip()))
    hb = {}
    for ln in r.stdout.splitlines()[1:]:
        m = re.match(r'\s*(\d+)\s+:(\d+)\s+(\S+)$', ln)
        if not m:
            refuse('an hb_table row this reader does not parse: %r' % ln)
        hb[m.group(3)] = int(m.group(1))
    E = sorted(int(n[1:]) for n in hb if re.fullmatch(r'e\d+', n))
    D = sorted(int(n[1:]) for n in hb if re.fullmatch(r'd\d+', n))
    if E != list(range(0, 11)) or not D or D != list(range(0, D[-1] + 1)) or 'efull' not in hb or 'dfull' not in hb:
        refuse('the names are not e0..e10, efull, d0..dK, dfull (%r, %r)' % (E, D))
    K = D[-1]
    e = [hb['e%d' % k] for k in E]
    d = [hb['d%d' % k] for k in D]
    de = [None] + [e[k] - e[k - 1] for k in range(1, len(e))]
    dd = [None] + [d[k] - d[k - 1] for k in range(1, len(d))]
    print('LOG %s: %s; %d readings' % (os.path.basename(log), exits[-1], len(hb)))
    print('  k   e_k (y9R t≠0 arm)   Δe_k      d_k (y8R)   Δd_k')
    for k in range(0, max(len(e), len(d))):
        print('  %-3d %10s %10s %12s %10s' % (
            k, e[k] if k < len(e) else '', de[k] if k < len(e) and de[k] is not None else '',
            d[k] if k < len(d) else '', dd[k] if k < len(d) and dd[k] is not None else ''))
    print('  full %8d %23d' % (hb['efull'], hb['dfull']))

    sp1 = [('e9 < %d' % BUDGET, e[9] < BUDGET), ('e10 ≥ %d' % BUDGET, e[10] >= BUDGET), ('efull ≥ %d' % BUDGET, hb['efull'] >= BUDGET),
           ('every d_k and dfull < %d' % BUDGET, max(d + [hb['dfull']]) < BUDGET)]
    late, early = sum(de[6:11]) / 5.0, sum(de[1:6]) / 5.0
    walk_d, walk_e = d[12] - d[0] if K >= 12 else None, e[10] - e[0]
    kmax = max(range(1, 11), key=lambda k: de[k])
    print('\n== SCORE (PREDICTIONS-STEP-PROFILE)')
    print('  SP1 %s  %s' % ('HOLDS' if all(v for _, v in sp1) else 'FALSE', '; '.join('%s %s' % (n, 'yes' if v else 'NO') for n, v in sp1)))
    if not all(v for _, v in sp1):
        print('      SP2-SP5 are VOID by the pin (the counts do not reproduce what crossed); printed for the record only')
    print('  SP2 %s  mean Δe6..10 = %.1f, mean Δe1..5 = %.1f, ratio %s (≥ 2 predicted)' % (
        'HOLDS' if early > 0 and late >= 2 * early else 'FALSE', late, early, ('%.2f' % (late / early)) if early > 0 else 'undefined'))
    if walk_d is None:
        print('  SP3 UNSCORABLE  the d-series stops at d%d, before d12' % K)
    else:
        print('  SP3 %s  d12 − d0 = %d vs (e10 − e0)/2 = %.1f' % ('HOLDS' if walk_d < walk_e / 2.0 else 'FALSE', walk_d, walk_e / 2.0))
    print('  SP4 %s  e0 = %d (< 100000 predicted)' % ('HOLDS' if e[0] < 100000 else 'FALSE', e[0]))
    print('  SP5 %s  the largest Δe_k is at k = %d (Δ %d); predicted k ∈ %s' % (
        'HOLDS' if kmax in NESTED else 'FALSE', kmax, de[kmax], sorted(NESTED)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
