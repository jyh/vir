#!/usr/bin/env python3
"""extra_925.py — STATUS-vir row 925, written AFTER the census ran (CENSUS-CHAIN-FORMS-925 declares it; nothing here was
pinned): four readings the pin did not name, each from forms_925.py's own engine (imported, not edited).

usage (from brownfield/): python3 -I -B object-NEXT887/row925/extra_925.py [--chains K]   (row 926: forms_925's K pin)
  E1 R234 = slash + next + add (the readings the decision could adopt together, COMMA left out), against R0 and R34.
  E2 the WORDS the detectors missed, read as tier 2 too: a body piece naming an addendum (`addend`, `Add. N`), and the rest of a
     line from a mid-line `Next:`; which moves each adds beyond R34.
  E3 section D's stored-run verdicts with a difflib count (changed lines, a shift counted once).
  E4 the module each moved log's header built (logged-build's `file=`/`targets=`), for the hand reading of ownership.
"""
import difflib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import forms_925 as F  # noqa: E402

C = F.C
PIECES = F.pieces
ADD_WORD = re.compile(r'(?i)addend|\badd\.\s*\d')


def pieces_words(text):
    out = []
    for i, kind, p in PIECES(text):
        if kind != 'body':
            out.append((i, kind, p))
        elif ADD_WORD.search(p):
            out.append((i, 'add-word', p))
        elif 'Next:' in p:
            k = p.index('Next:')
            out += [(i, 'body', p[:k]), (i, 'next-word', p[k:])]
        else:
            out.append((i, kind, p))
    return out


def moves(forms, words=False):
    F._cache.clear()
    F.pieces = pieces_words if words else PIECES
    try:
        out = {}
        for title, span, stages in C.CHAINS:
            o, u, a, w = F.attribute_r(span, stages, forms)
            out[title] = (tuple(len(ns) for _, ns in o), tuple(u), {n: x[0] for n, x in w.items()}, stages)
        return out
    finally:
        F.pieces = PIECES
        F._cache.clear()


def show(name, got, ref, refname):
    n = 0
    for title in got:
        fig, u, w, stages = got[title]
        rfig, ru, rw, _ = ref[title]
        mv = sorted(x for x in set(w) | set(rw) if w.get(x) != rw.get(x))
        if fig == rfig and u == ru and not mv:
            continue
        n += 1
        print('  %s: stages %s -> %s' % (title.split(' (')[0], '·'.join(map(str, rfig)), '·'.join(map(str, fig))))
        for x in mv:
            print('    bf-%d: %s -> %s  [%s]' % (x, stages[rw[x]][0] if x in rw else 'UNCITED',
                                              stages[w[x]][0] if x in w else 'UNCITED', C.header_module(x)))
    print('  %s against %s: %d of %d chains differ' % (name, refname, n, len(got)))


def main():
    r0 = moves(())
    r34 = moves(('next', 'add'))
    print('## E1 R234 = slash + next + add')
    r234 = moves(('slash', 'next', 'add'))
    show('R234', r234, r0, 'R0')
    show('R234', r234, r34, 'R34')
    print('\n## E2 the words, read as tier 2 too (R34W), and with slash (R234W)')
    show('R34W', moves(('next', 'add'), words=True), r34, 'R34')
    show('R234W', moves(('slash', 'next', 'add'), words=True), r234, 'R234')
    print('\n## E3 the stored runs by difflib (changed lines = + and - lines of a unified diff)')
    for rel, who, k, s in F.stored_runs():
        cells = []
        for rname, forms in F.READINGS.items():
            got = F.report_under(forms, k)
            d = [x for x in difflib.unified_diff(s.split('\n'), got.split('\n'), lineterm='', n=0)
                 if x[:1] in '+-' and not x.startswith(('+++', '---'))]
            cells.append('%s %s' % (rname, 'SAME' if got == s else 'MOVES(-%d +%d)' % (
                sum(1 for x in d if x[0] == '-'), sum(1 for x in d if x[0] == '+'))))
        print('  %-28s K=%2d  %s' % (rel, k, ' · '.join(cells)))
    print('\n## E4 the module of each log any reading moves (R1 R2 R3 R4 R34 RALL R234)')
    seen = set()
    for forms in [f for f in F.READINGS.values() if f] + [('slash', 'next', 'add')]:
        got = moves(forms)
        for title in got:
            w, rw, stages = got[title][2], r0[title][2], got[title][3]
            for x in sorted(set(w) | set(rw)):
                if w.get(x) != rw.get(x) and x not in seen:
                    seen.add(x)
                    print('  bf-%d  %s  (R0 %s)' % (x, C.header_module(x), stages[rw[x]][0] if x in rw else 'UNCITED'))
    print('  %d logs' % len(seen))


if __name__ == '__main__':
    if F.pin_chains(sys.argv)[1:]:   # (row 926) a leading `--chains K` only; anything else is refused
        print('usage: extra_925.py [--chains K]')
        sys.exit(2)
    main()
