#!/usr/bin/env python3
"""predict_tl.py (STATUS-vir row 917, PREDICTIONS-T-BOOLNOT-LAYER BL6): derive the predicted cJSON TL file from the STORED one by the
one rewrite the rule claims, before T is changed. Row 511's layer reading of `%lnot = xor i1 A, true` is bool_xor(A, true) =
or[and[A, not true], and[not A, true]]; row 917's is `not A`. A is read from the stored text, never typed.

usage (any cwd): python3 -I probes/boolnotlayer/predict_tl.py OUT      (OUT must not exist)
Prints the site count, A, both sizes and sha256/12, and the operand-count deltas inside the replaced text; rc 1 unless exactly one
site is found with the same A in both places."""
import hashlib
import os
import re
import sys

B = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TL = os.path.join(B, 'Brownfield', 'TL_cjson_minify_mcvj.lean')
A = r'(\(\.fst (?:\(\.snd )*\(\.var \d+\)\)*)'
PAT = re.compile(r'\(\.prim \.or \[\(\.prim \.and \[' + A + r', \(\.prim \.not \[\(\.const \(\.bool true\)\)\]\)\]\), '
                 r'\(\.prim \.and \[\(\.prim \.not \[' + A + r'\]\), \(\.const \(\.bool true\)\)\]\)\]\)')


def main(argv):
    if len(argv) != 2 or os.path.exists(argv[1]):
        print(__doc__, file=sys.stderr)
        return 2
    old = open(TL, 'rb').read().decode('utf-8')
    hits = list(PAT.finditer(old))
    print('bool_xor(A, true) sites in the stored TL: %d' % len(hits))
    for h in hits:
        print('  A1 == A2: %s; A = %s' % (h.group(1) == h.group(2), h.group(1)))
    if len(hits) != 1 or hits[0].group(1) != hits[0].group(2):
        return 1
    h = hits[0]
    seg_new = '(.prim .not [' + h.group(1) + '])'
    new = old[:h.start()] + seg_new + old[h.end():]
    print('`(.prim .or ` in the stored TL: %d; in the predicted: %d' % (old.count('(.prim .or '), new.count('(.prim .or ')))
    for name, t in (('stored', old), ('predicted', new)):
        b = t.encode('utf-8')
        print('%-9s %d B sha256/12=%s' % (name, len(b), hashlib.sha256(b).hexdigest()[:12]))
    with open(argv[1], 'xb') as f:
        f.write(new.encode('utf-8'))
    print('operand deltas inside the replaced text (predicted minus stored):')
    for tok in ('(.prim .or ', '(.prim .and ', '(.prim .not ', '(.const (.bool ', '(.fst ', '(.snd ', '(.var '):
        print('  %-16s %+d' % (tok, seg_new.count(tok) - h.group(0).count(tok)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
