#!/usr/bin/env python3
"""splice_m2_tail.py — STATUS-vir row 600 stage 3 (fix F1 of bf-328): the TAIL of m2's default block, as Lean `Code` text.

Reads `def mvRet : Code := …` from Brownfield/GreenUnescM2Cv.lean (tools/default_block_cv.py's output, spliced there by
tools/mk_unesc_m2_cv.py) and walks: the top `.ite`'s ELSE arm (t + 1 ≠ 0, the arm with the probe), then its first FOUR bindings
(letE, letOp .load, letE, letOp .store: `*to++ = ' '` with its probe). What remains is the tail: the second guard and both of its
arms (`*--to = '\\0'`). Prints:
  - LIVE: the tail's free outer indices (0 = the most recent binding; 4 = the block's state, 5 = the dispatcher's fix atom);
  - TEXT: the tail VERBATIM (a byte substring of mvRet's text, never retyped and never renumbered).
REFUSES (rc 2) unless the walk meets exactly those four binders and LIVE ⊆ {4, 5}: the cut's proof substitutes the four bindings'
values in front of the state, and that is sound for ANY values only when the tail reads none of them.
usage: python3 -I tools/splice_m2_tail.py [--def NAME]     (any cwd)"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'GreenUnescM2Cv.lean')


def parse(s, i):
    """s[i] is '(' or '['. Returns ((open, start, end, items), end) with items nested nodes or (token, start, end)."""
    open_c = s[i]
    close_c = {'(': ')', '[': ']'}[open_c]
    j, items, tok, tstart = i + 1, [], '', None
    while s[j] != close_c:
        c = s[j]
        if c in '([':
            if tok.strip():
                items.append((tok.strip(), tstart, j))
                tok = ''
            node, j = parse(s, j)
            items.append(node)
            continue
        if c == ' ' or (open_c == '[' and c == ','):
            if tok.strip():
                items.append((tok.strip(), tstart, j))
            tok = ''
        else:
            if not tok:
                tstart = j
            tok += c
        j += 1
    if tok.strip():
        items.append((tok.strip(), tstart, j))
    return (open_c, i, j + 1, items), j + 1


def is_node(x):
    return len(x) == 4


def head(n):
    return n[3][0][0] if n[3] and not is_node(n[3][0]) else None


def free_vars(n, depth, out):
    """Collect free indices (relative to the tail's root) of `.var i` under letE/letOp binders."""
    h = head(n)
    if h == '.var':
        i = int(n[3][1][0])
        if i >= depth:
            out.add(i - depth)
        return
    kids = [x for x in n[3] if is_node(x)]
    if h in ('.letE', '.letOp'):
        *pre, k = kids
        for x in pre:
            free_vars(x, depth, out)
        free_vars(k, depth + 1, out)
        return
    for x in kids:
        free_vars(x, depth, out)


def main(argv):
    name = argv[argv.index('--def') + 1] if '--def' in argv else None
    lines = open(SRC, encoding='utf-8').read().split('\n')
    hits = [l for l in lines if l.startswith('def mvRet : Code := ')]
    if len(hits) != 1:
        print('splice_m2_tail: REFUSED, %d `def mvRet : Code :=` lines' % len(hits), file=sys.stderr)
        return 2
    s = hits[0][len('def mvRet : Code := '):]
    root, end = parse(s, 0)
    if end != len(s) or head(root) != '.ite':
        print('splice_m2_tail: REFUSED, mvRet is not one `.ite`', file=sys.stderr)
        return 2
    cond, thn, els = [x for x in root[3] if is_node(x)]
    node, walked = els, []
    for want in ('.letE', '.letOp', '.letE', '.letOp'):
        if head(node) != want:
            print('splice_m2_tail: REFUSED, binder %d is %r, not %r' % (len(walked), head(node), want), file=sys.stderr)
            return 2
        walked.append(want if want == '.letE' else want + ' ' + node[3][1][0])
        node = [x for x in node[3] if is_node(x)][-1]
    if walked != ['.letE', '.letOp .load', '.letE', '.letOp .store'] or head(node) != '.ite':
        print('splice_m2_tail: REFUSED, walked %s to %r' % (walked, head(node)), file=sys.stderr)
        return 2
    live = set()
    free_vars(node, 0, live)
    if not live <= {4, 5}:
        print('splice_m2_tail: REFUSED, LIVE = %s reads a binding the cut does not carry' % sorted(live), file=sys.stderr)
        return 2
    text = s[node[1]:node[2]]
    print('LIVE: %s (4 = the state, 5 = the fix atom); walked %s' % (sorted(live), walked), file=sys.stderr)
    if name:
        print('def %s : Code := %s' % (name, text))
    else:
        print(text)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
