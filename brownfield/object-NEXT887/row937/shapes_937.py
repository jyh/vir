#!/usr/bin/env python3
"""shapes_937.py — STATUS-vir row 937: every `bf-` token shape, and what tools/chain_logs.py's `cites` reads on each line that
holds a token whose digits run straight into a letter or `_` (a PLACEHOLDER shape: `bf-0NN`, `bf-85x`).

Axis 1 (the row's population): every file named in CHAINS, then every RESULTS-*.md at brownfield/ not already named.
Axis 2 (a second population, by another needle): every *.md at brownfield/, the `bf-\\d+[A-Za-z_]` needle alone.
For each hit it prints the file, line, token, the number `bf-(\\d+)` would take from the token, whether that number is in
`cites(line)` (the tool's live rule), and the declared chains naming the file. Run before row 937's rule (object-NEXT887/row937/red/)
and after it (beside this file): the `read` column is the only one the rule moves.

usage (from brownfield/): python3 -I -B object-NEXT887/row937/shapes_937.py"""
import collections
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
sys.dont_write_bytecode = True
import chain_logs as C  # noqa: E402

TOK = re.compile(r'bf-([0-9A-Za-z<>{}_]*)')
HAZ = re.compile(r'bf-(\d+)[A-Za-z_]')


def chain_files():
    out = collections.OrderedDict()
    for ci, (_, _, stages) in enumerate(C.CHAINS, 1):
        for _, files in stages:
            for f in files:
                out.setdefault(f, [])
                if ci not in out[f]:
                    out[f].append(ci)
    return out


def lines(f):
    with open(os.path.join(ROOT, f), encoding='utf-8') as fh:
        return fh.read().splitlines()


def hit_row(f, ln, line, tok, n, cf):
    read = 'READ' if n in C.cites(line) else 'not read'
    return '  %s:%d %s -> %d %s; chains %s' % (f, ln, tok, n, read, ','.join(map(str, cf.get(f, []))) or '-')


def main():
    cf = chain_files()
    results = sorted(f for f in os.listdir(ROOT) if f.startswith('RESULTS-') and f.endswith('.md'))
    pop = list(cf) + [f for f in results if f not in cf]
    shapes, haz = collections.Counter(), []
    for f in pop:
        for ln, line in enumerate(lines(f), 1):
            for m in TOK.finditer(line):
                t = m.group(1)
                if re.fullmatch(r'\d+', t):
                    shapes['digits'] += 1
                elif re.match(r'\d+[A-Za-z_<>{}]', t):
                    shapes['digits, then a letter'] += 1
                    haz.append((f, ln, line, 'bf-' + t, int(re.match(r'\d+', t).group(0))))
                elif t == '':
                    shapes['no digit, no letter'] += 1
                else:
                    shapes['a letter first'] += 1
    print('shapes_937 axis 1: %d declared chain files (%d chains) + %d RESULTS pages not among them = %d files'
          % (len(cf), len(C.CHAINS), len([f for f in results if f not in cf]), len(pop)))
    print('  tokens by shape: ' + ' · '.join('%s %d' % (k, shapes[k]) for k in
                                             ('digits', 'digits, then a letter', 'a letter first', 'no digit, no letter')))
    print('  digits, then a letter: %d (in a declared chain file: %d)' % (len(haz), sum(1 for h in haz if h[0] in cf)))
    for f, ln, line, tok, n in haz:
        print(hit_row(f, ln, line, tok, n, cf))
    pages = sorted(f for f in os.listdir(ROOT) if f.endswith('.md'))
    hits = []
    for f in pages:
        for ln, line in enumerate(lines(f), 1):
            for m in HAZ.finditer(line):
                hits.append((f, ln, line, m.group(0)[:-1] + '…', int(m.group(1))))
    print('shapes_937 axis 2: %d *.md pages; the needle bf-\\d+[A-Za-z_]: %d hits (in a declared chain file: %d)'
          % (len(pages), len(hits), sum(1 for h in hits if h[0] in cf)))
    for f, ln, line, tok, n in hits:
        print(hit_row(f, ln, line, tok, n, cf))
    print('shapes_937: rc 0')
    return 0


if __name__ == '__main__':
    sys.exit(main())
