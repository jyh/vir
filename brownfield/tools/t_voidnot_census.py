#!/usr/bin/env python3
"""t_voidnot_census.py (row 910, PREDICTIONS-T-VOIDNOT VN1-VN4): two copies of T over EVERY .ll under brownfield/ outside .lake
(found by `find`, sorted: t_unchanged's glob misses object-NEXT887/obj/, where cJSON is), × t_unchanged's 64 modes. NEW runs under
four configs (off, voidret, boolnot, both) against OLD with no flag. A run is SAME, REJ->ACC, REJ->REJ' (another message) or
ACC MOVED (OLD accepted and NEW's outcome differs). An outcome is t_unchanged's (its own outcome() is imported).
usage (from brownfield/): python3 -I tools/t_voidnot_census.py OLD_T.py NEW_T.py
Prints the population, then per config the counts and each differing file with its counts and whether the differing modes include
a layer mode. Exit 1 if config `off` differs anywhere or any config moves an ACC; 0 otherwise; 2 on a usage error.
LIMITS: the 64 modes are t_unchanged's six flags only (poison, layer, nodefault, movechk, movechk_join, capvar); the rules' other
interactions (framecap, heapcap, oneregion, ...) are read by reach_887's REC and WIDE modes, not here.
"""
import importlib.util
import itertools
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CONFIGS = [('off', {}), ('voidret', {'voidret': True}), ('boolnot', {'boolnot': True}),
           ('both', {'voidret': True, 'boolnot': True})]


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def population():
    out = subprocess.run(['find', '.', '-name', '*.ll', '-not', '-path', './.lake/*'], capture_output=True, text=True, check=True)
    return sorted(p[2:] if p.startswith('./') else p for p in out.stdout.split())


def main(argv):
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    TU = load(os.path.join(HERE, 't_unchanged.py'), 't_unchanged')
    old, new = TU.load(argv[1], 'T_old'), TU.load(argv[2], 'T_new')
    files = population()
    if not files:
        print('t_voidnot_census: REFUSED, no .ll files from %s (run from brownfield/)' % os.getcwd(), file=sys.stderr)
        return 2
    modes = list(itertools.product((False, True), repeat=6))
    print('population: %d .ll files (find, outside .lake) x %d modes = %d runs per config' % (len(files), len(modes),
                                                                                         len(files) * len(modes)))
    base = {}
    for f in files:
        src = open(f, encoding='utf-8').read()
        for mode in modes:
            base[(f, mode)] = TU.outcome(old, src, mode, {})
    bad = 0
    for name, kw in CONFIGS:
        cnt = {'SAME': 0, 'REJ->ACC': 0, "REJ->REJ'": 0, 'ACC MOVED': 0}
        per = {}
        for f in files:
            src = open(f, encoding='utf-8').read()
            for mode in modes:
                a, b = base[(f, mode)], TU.outcome(new, src, mode, kw)
                if a == b:
                    k = 'SAME'
                elif a[0] == 'ACC':
                    k = 'ACC MOVED'
                elif b[0] == 'ACC':
                    k = 'REJ->ACC'
                else:
                    k = "REJ->REJ'"
                cnt[k] += 1
                if k != 'SAME':
                    d = per.setdefault(f, {'REJ->ACC': 0, "REJ->REJ'": 0, 'ACC MOVED': 0, 'layer': 0, 'nonlayer': 0})
                    d[k] += 1
                    d['layer' if mode[1] else 'nonlayer'] += 1
        print('CONFIG %-8s same %d · REJ->ACC %d · REJ->REJ\' %d · ACC MOVED %d · files differing %d'
              % (name, cnt['SAME'], cnt['REJ->ACC'], cnt["REJ->REJ'"], cnt['ACC MOVED'], len(per)))
        for f, d in per.items():
            print('    %-55s REJ->ACC %3d  REJ->REJ\' %3d  ACC MOVED %d  (layer modes %d, non-layer %d)'
                  % (f, d['REJ->ACC'], d["REJ->REJ'"], d['ACC MOVED'], d['layer'], d['nonlayer']))
        bad += cnt['ACC MOVED'] + (len(per) if name == 'off' else 0)
    print('t_voidnot_census: %s' % ('FAIL (off differs or an ACC moved)' if bad else 'PASS (off: 0 differ; no ACC moved)'))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
