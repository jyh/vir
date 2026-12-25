#!/usr/bin/env python3
"""plants_925.py — STATUS-vir row 925: score_925 must move exactly the planted prediction. Each plant edits a copy of a run's
census-925.out at one line (addressed by anchor text and occurrence) and runs the scorer on it.

usage (from brownfield/): python3 -I object-NEXT887/row925/plants_925.py DIR     (DIR holds census-925.out)
"""
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PLANTS = [  # (name, the line to change, its replacement or None to delete, the prediction it must flip)
    ('P1 chain 25 at R3 reads R0', '    stages 1·5·0·1·1·4·0 -> 1·3·1·2·1·2·2', '    stages 1·5·0·1·1·4·0 -> 1·5·0·1·1·4·0', 'FC5'),
    ('P2 the probes T2-ONLY line dropped at R34 and RALL',
     '  T2-ONLY the probes through the proved compiler: 61 (owned by a tier-2 piece alone; dropping tier 2 would make each '
     'UNCITED)', None, 'FC7'),
    ('P3 SRC-A:15 loses its last item', '  COMMA RESULTS-S2B-SRC-A.md:15  prefix bf-213  items 215 216 218 220..222 224..227 '
     '229..231 241', '  COMMA RESULTS-S2B-SRC-A.md:15  prefix bf-213  items 215 216 218 220..222 224..227 229..231', 'FC1'),
]


def main(d):
    base = open(os.path.join(d, 'census-925.out'), encoding='utf-8').read().split('\n')
    ok = 0
    for name, old, new, want in PLANTS:
        if old not in base:
            print('%s: ANCHOR NOT FOUND' % name)
            continue
        lines = [x for x in base if x != old] if new is None else [new if x == old else x for x in base]
        t = tempfile.mkdtemp()
        try:
            open(os.path.join(t, 'census-925.out'), 'w', encoding='utf-8').write('\n'.join(lines))
            r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'score_925.py'), t], capture_output=True, text=True)
        finally:
            shutil.rmtree(t)
        moved = sorted(x.split()[0] for x in r.stdout.split('\n') if '(RECORDED' in x)
        good = r.returncode == 1 and moved == [want]
        ok += good
        print('%s: scorer rc %d, moved %s (want [%s]) %s' % (name, r.returncode, moved, want, 'OK' if good else 'MISS'))
    print('plants_925: %d of %d plants move exactly their prediction' % (ok, len(PLANTS)))
    return 0 if ok == len(PLANTS) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
