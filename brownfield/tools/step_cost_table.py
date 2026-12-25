#!/usr/bin/env python3
"""step_cost_table.py — STATUS-vir row 611, POST HOC (written after bf-346 was read; it scores nothing): each step's heartbeat
increment beside the T step it walks.

usage: python3 -I tools/step_cost_table.py LOG      (LOG = the step profile's audit log, e.g. logs/bf-346.log)

Joins tools/step_profile_score.py's two series (read through tools/hb_table.py) with the T arm each one walks, both DECIDED by
evaluation, as the stepper decides them from context: y9R's `t ≠ 0` arm at t = 1 (tools/cut_planner.py's calibration arm) and
y8R's at t = o = 1 (0 ≤ t ≤ o, y8R's hypotheses). Each row prints the step's kind, its PRIM COUNT (the `.prim` nodes in an ite's
condition, or in a load's or store's OFFSET operand; 0 for letE and `.m`), its increment and its text. Refuses (rc 2) unless
each series has exactly one increment per step of its arm.
"""
import importlib.util
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ATT = os.path.join(ROOT, 'attempts', 'StepProfileM2.lean')


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def prims(o):
    if isinstance(o, tuple) and o and o[0] == 'prim':
        return 1 + sum(prims(a) for a in o[2])
    if isinstance(o, (tuple, list)):
        return sum(prims(e) for e in o if isinstance(e, (tuple, list)))
    return 0


def nodes(c, env, CP):
    """The decided arm's NODES (the step tuples carry only text), in order."""
    out = []
    while c[0] not in ('ret', 'app'):
        out.append(c)
        if c[0] == 'ite':
            c = c[2] if CP.ev(c[1], env) else c[3]
        else:
            c = c[3] if c[0] == 'letE' else c[4]
    return out


class Refuse(Exception):
    pass


def join(log, CP):
    """(hb by name, [(title, prefix, [(k, node, kind, prims, delta, text)])]) — the two series joined to their decided arms."""
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'hb_table.py'), ATT, log], capture_output=True, text=True)
    if r.returncode != 0:
        raise Refuse('hb_table rc %d' % r.returncode)
    hb = {m.group(3): int(m.group(1)) for m in (re.match(r'\s*(\d+)\s+:(\d+)\s+(\S+)$', l) for l in r.stdout.splitlines()[1:]) if m}
    name, ll, flags, tl = [p for p in CP.PROGRAMS if p[0] == 'm2'][0]
    prog, info = CP.build(name, ll, flags, tl)[:2]
    bl = {b[0]: b for b in CP.blocks_of(prog, info)}
    lay = [n for _, n in info['layout']]
    t, o = lay.index('to') + 1, lay.index('from.addr') + 1
    out = []
    for title, p, arm in [('y9R t≠0 arm (e)', 'e', nodes(bl[9][2], {t: 1}, CP)), ('y8R (d)', 'd', nodes(bl[8][2], {t: 1, o: 1}, CP))]:
        ks = sorted(int(n[1:]) for n in hb if re.fullmatch(p + r'\d+', n))
        if ks != list(range(0, len(arm) + 1)):
            raise Refuse('%s has cuts %r for an arm of %d steps' % (title, ks, len(arm)))
        steps = []
        for k, c in enumerate(arm, 1):
            kind, text, _ = CP.node_step(c)
            pc = prims(c[1]) if c[0] == 'ite' else (prims(c[2][1]) if kind in ('load', 'store') else 0)
            steps.append((k, c, kind, pc, hb['%s%d' % (p, k)] - hb['%s%d' % (p, k - 1)], text))
        out.append((title, p, steps))
    return hb, out


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    CP = load('cut_planner')
    try:
        hb, series = join(argv[1], CP)
    except Refuse as e:
        print('step_cost_table: REFUSED, %s' % e)
        return 2
    rows = []
    for title, p, steps in series:
        n = len(steps)
        print('== %s: %d steps, walk %d (%s%d − %s0)' % (title, n, hb['%s%d' % (p, n)] - hb[p + '0'], p, n, p))
        for k, c, kind, pc, delta, text in steps:
            rows.append((kind, pc, delta))
            print('  %2d %-5s prims %d  Δ %6d  %s' % (k, kind, pc, delta, text))
    print('== by kind and prim count (both series)')
    for key in sorted({(k, pc) for k, pc, _ in rows}):
        ds = [d for k, pc, d in rows if (k, pc) == key]
        print('  %-5s prims %d  n %d  Δ %s' % (key[0], key[1], len(ds), ', '.join(str(d) for d in ds)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
