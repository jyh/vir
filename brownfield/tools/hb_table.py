#!/usr/bin/env python3
"""hb_table.py — read an hb_profile audit's log against its file: one row per declaration (its line, name, heartbeats).

usage: python3 -I tools/hb_table.py ATTEMPT.lean LOG [--top N]

Each `#count_heartbeats in` line of ATTEMPT is matched to the log's info at that line ("<file>:<line>:<col>: Used N heartbeats");
the declaration's name is read from the item that follows it. Refuses (rc 2) unless every `#count_heartbeats in` line has exactly
one reading and the log holds no reading at any other line.
"""
import re
import sys


def main(argv):
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    att, log = argv[1], argv[2]
    top = int(argv[argv.index('--top') + 1]) if '--top' in argv else 0
    lines = open(att, encoding='utf-8').read().split('\n')
    sites = {}
    for i, ln in enumerate(lines, 1):
        if ln == '#count_heartbeats in':
            name = None
            for ln2 in lines[i:i + 40]:
                m = re.match(r"(theorem|example)\s*([A-Za-z_][A-Za-z0-9_'!?]*)?", ln2)
                if m:
                    name = m.group(2) if m.group(1) == 'theorem' else 'example'
                    break
            sites[i] = name
    reads, plain = {}, []
    for ln in open(log, encoding='utf-8', errors='replace'):
        m = re.search(r':(\d+):\d+: Used (\d+) heartbeats', ln)
        if m:
            reads.setdefault(int(m.group(1)), []).append(int(m.group(2)))
            continue
        m = re.match(r'Used (\d+) heartbeats', ln)
        if m:   # the audit arm's `lake env lean` prints the info WITHOUT a position, in file order
            plain.append(int(m.group(1)))
    if plain and reads:
        print('hb_table: REFUSED, the log mixes positioned and plain readings', file=sys.stderr)
        return 2
    if plain:
        if len(plain) != len(sites):
            print('hb_table: REFUSED, %d plain readings for %d sites' % (len(plain), len(sites)), file=sys.stderr)
            return 2
        reads = {k: [v] for k, v in zip(sorted(sites), plain)}
    bad = [k for k in sites if len(reads.get(k, [])) != 1] + [k for k in reads if k not in sites]
    if bad:
        print('hb_table: REFUSED, lines without exactly one reading or readings at no site: %s' % sorted(bad), file=sys.stderr)
        return 2
    rows = sorted(((reads[k][0], k, sites[k]) for k in sites), reverse=True)
    total = sum(r[0] for r in rows)
    print('declarations %d, total %d heartbeats (x1000), max %d' % (len(rows), total, rows[0][0]))
    for hb, k, n in (rows[:top] if top else rows):
        print('%8d  :%-5d %s' % (hb, k, n))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
