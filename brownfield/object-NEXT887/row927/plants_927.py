#!/usr/bin/env python3
"""plants_927.py — STATUS-vir row 927: score_927 can FAIL. Each plant copies OUT, edits one file by a whole-path name, scores
the copy in process, and must flip exactly the verdicts it names (against the unplanted OUT's verdicts).
usage (from brownfield/): python3 -I -B object-NEXT887/row927/plants_927.py OUT   (rc 0 iff every plant flips exactly its own)"""
import contextlib
import io
import os
import re
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import score_927 as S  # noqa: E402


def sub(pat, rep, count=1):
    return lambda s: re.sub(pat, rep, s, count=count, flags=re.M)


PLANTS = [
    ('P1 a selftest arm lost', 'chain-logs-selftest.out', sub(r'5 of 5', '4 of 5'), ['TL1']),
    ('P2 a tiered stage figure off by one', 'tiers-next,add-26.out',
     sub(r'^(  u32_add concrete, steps 1-4 \(row 521\) +)16 ', r'\g<1>15 '), ['TL3', 'TL4', 'TL8']),
    # (P2's first cut named TL3 and TL4 only: TL8's order clause compares tiers-swapped-26.out with this same file)
    ('P3 a TIER-2 ONLY line lost', 'tiers-add-31.out', sub(r'^  TIER-2 ONLY sudo B1: .*\n', ''), ['TL7']),
    ('P4 a refusal that exits 0', 'refusals.out', sub(r'^\[--tiers slash\] rc=5$', '[--tiers slash] rc=0'), ['TL8']),
    ('P5 a mutant not red as named', 'mutants-927.out', sub(r'RED as named$', 'NOT AS NAMED'), ['TL10']),
    ('P6 an unmoved chain moves at the default', 'default-26.out', sub(r'^(  0A +)1 ', r'\g<1>2 '), ['TL4', 'TL6']),
]


def verdicts(out):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        S.main(out)
    return {l.split()[0]: l.split()[1] for l in buf.getvalue().splitlines() if re.match(r'^TL\d+ ', l)}


def main(out):
    base, bad = verdicts(out), 0
    for name, f, edit, want in PLANTS:
        tmp = tempfile.mkdtemp(prefix='plant927-')
        try:
            d = os.path.join(tmp, 'out')
            shutil.copytree(out, d)
            p = os.path.join(d, f)
            old = open(p, encoding='utf-8').read()
            new = edit(old)
            open(p, 'w', encoding='utf-8').write(new)
            got = verdicts(d)
            flipped = sorted((k for k in got if got[k] != base[k]), key=lambda s: int(s[2:]))
            ok = new != old and flipped == want
        finally:
            shutil.rmtree(tmp)
        bad += not ok
        print('%-42s %-24s flipped %s want %s %s' % (name, f, flipped, want, 'AS NAMED' if ok else 'NOT AS NAMED'))
    print('plants_927: %d of %d flip exactly their named verdicts' % (len(PLANTS) - bad, len(PLANTS)))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
