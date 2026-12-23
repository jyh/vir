#!/usr/bin/env python3
"""step_profile2_score.py — STATUS-vir row 613: score PREDICTIONS-STEP-PROFILE-2 from the audit's log, written BEFORE the build.

usage: python3 -I tools/step_profile2_score.py LOG     (any cwd; the attempt is attempts/StepProfileM2b.lean)

Reads every reading through tools/hb_table.py (one reading per `#count_heartbeats in`, or it refuses), and bf-346's e10 and Δe6
from logs/bf-346.log the same way (attempts/StepProfileM2.lean). Prints the four series with their increments and PP1–PP5 by the
pin's thresholds. W(load, 1) = W(load, 2)/2 is derived from bf-346 by tools/weighted_planner.py's Model, not typed.
"""
import importlib.util
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ATT2 = os.path.join(ROOT, 'attempts', 'StepProfileM2b.lean')
ATT1 = os.path.join(ROOT, 'attempts', 'StepProfileM2.lean')
LOG1 = os.path.join(ROOT, 'logs', 'bf-346.log')


def refuse(msg):
    print('step_profile2_score: REFUSED, ' + msg)
    sys.exit(2)


def readings(att, log):
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'hb_table.py'), att, log], capture_output=True, text=True)
    if r.returncode != 0:
        refuse('hb_table rc %d on %s: %s' % (r.returncode, os.path.basename(log), r.stderr.strip()))
    out = {}
    for ln in r.stdout.splitlines()[1:]:
        m = re.match(r'\s*(\d+)\s+:(\d+)\s+(\S+)$', ln)
        if not m:
            refuse('an hb_table row this reader does not parse: %r' % ln)
        out[m.group(3)] = int(m.group(1))
    return out


def series(hb, p):
    ks = sorted(int(n[len(p):]) for n in hb if re.fullmatch(p + r'\d+', n))
    if not ks or ks != list(range(0, ks[-1] + 1)):
        refuse('series %s has cuts %r' % (p, ks))
    v = [hb['%s%d' % (p, k)] for k in ks]
    return v, [None] + [v[k] - v[k - 1] for k in range(1, len(v))]


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    log = argv[1]
    exits = [l.strip() for l in open(log, encoding='utf-8', errors='replace') if l.startswith('saltbuild EXIT=')]
    if not exits:
        refuse('the log has no saltbuild EXIT= line')
    hb = readings(ATT2, log)
    hb1 = readings(ATT1, LOG1)
    spec = importlib.util.spec_from_file_location('weighted_planner', os.path.join(HERE, 'weighted_planner.py'))
    WP = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(WP)
    w1 = WP.Model().W('load', 1)
    e10, de6 = hb1['e10'], hb1['e6'] - hb1['e5']
    S = {p: series(hb, p) for p in ('f', 'g', 'z', 'y')}
    print('LOG %s: %s; %d readings. bf-346: e10 %d, Δe6 %d; derived W(load,1) %.1f' % (
        os.path.basename(log), exits[-1], len(hb), e10, de6, w1))
    n = max(len(S[p][0]) for p in S)
    print('  k ' + ''.join('%10s %8s' % (p + '_k', 'Δ' + p) for p in ('f', 'g', 'z', 'y')))
    for k in range(n):
        row = '  %-2d' % k
        for p in ('f', 'g', 'z', 'y'):
            v, d = S[p]
            row += '%10s %8s' % (v[k] if k < len(v) else '', d[k] if k < len(v) and d[k] is not None else '')
        print(row)
    print('  full %8d %18d %37d' % (hb['ffull'], hb['gfull'], hb['yfull']))
    print('  r10 %d (bf-346 e10 %d)' % (hb['r10'], e10))

    # the pin's error rule: a series holding an erroring cut makes every prediction that uses it UNSCORABLE
    starts = [(i + 1, m.group(1)) for i, l in enumerate(open(ATT2, encoding='utf-8').read().split('\n'))
              for m in [re.match(r'theorem (\S+) ', l)] if m]
    bad = set()
    for l in open(log, encoding='utf-8', errors='replace'):
        m = re.search(r'StepProfileM2b\.lean:(\d+):\d+: error', l) or re.search(r'^error: attempts/StepProfileM2b\.lean:(\d+):', l)
        if m:
            site = [nm for s, nm in starts if s <= int(m.group(1))][-1]
            print('  ERROR at :%s in %s' % (m.group(1), site))
            bad.add(re.sub(r'(\d+|full)$', '', site))

    def verdict(uses, ok):
        hit = sorted(set(uses) & bad)
        return ('UNSCORABLE (series %s errored)' % ','.join(hit)) if hit else ('HOLDS' if ok else 'FALSE')
    f, df = S['f']
    g, dg = S['g']
    z, dz = S['z']
    y, dy = S['y']
    pp1 = abs(hb['r10'] - e10) <= 0.01 * e10
    lo, hi = w1 / 2.0, w1 * 2.0
    print('\n== SCORE (PREDICTIONS-STEP-PROFILE-2)')
    print('  PP1 %s  r10 %d vs e10 %d (%+.2f%%)' % (verdict(['r'], pp1), hb['r10'], e10, 100.0 * (hb['r10'] - e10) / e10))
    if not pp1:
        print('      PP2-PP5 are VOID by the pin; printed for the record only')
    print('  PP2 %s  Δf2 %d, Δg2 %d in [%.1f, %.1f]' % (verdict(['f', 'g'], lo <= df[2] <= hi and lo <= dg[2] <= hi), df[2], dg[2], lo, hi))
    print('  PP3 %s  Δf6 %d, Δg6 %d (< 5000 each)' % (verdict(['f', 'g'], df[6] < 5000 and dg[6] < 5000), df[6], dg[6]))
    print('  PP4 %s  Δz6 %d vs 0.6 × Δe6 = %.1f (ratio %.3f)' % (verdict(['z'], dz[6] <= 0.6 * de6), dz[6], 0.6 * de6, dz[6] / float(de6)))
    wz, wy = z[-1] - z[0], y[-1] - y[0]
    print('  PP5 %s  y walk %d vs 0.5 × z walk %d = %.1f' % (verdict(['z', 'y'], wy < 0.5 * wz), wy, wz, 0.5 * wz))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
