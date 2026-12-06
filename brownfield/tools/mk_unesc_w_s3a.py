#!/usr/bin/env python3
"""mk_unesc_w_s3a.py — STATUS-vir row 823 S3a (PREDICTIONS-UNESC-W-S3A): the TAG-INDEPENDENT block lemmas of sudo 1.9.5p2's
set_cmnd W twin's outer loop, PORTED from D6's hardened value proof (Brownfield/GreenUnescD6CvJV2.lean: d18F, d18T, d11V, d14V,
nullV, d17V; S2a: D6 b11, b14, b17, b18 = W b21, b24, b27, b28 up to the slot map) with the SAME tactic text, GENERATED.
D6's d13V is NOT ported: it crosses W's `for.inc52`, one of S2a's two DIFF blocks (S3b, by hand). The lemmas hold at ANY tag of
from (after the last argument it is 0), so the triple is `TVwg` (W's `TWv`, the tag a parameter `tg` after av). Replacements,
each refused unless found at its stated count:
- the triple: `TVdv fr ua Lf Lu ff` (7) → `TVwg NewArgv call s1 s2 La Lc L1 L2 fa f1 f2`;
- the slots: `N sz kk sa ka` with N a numeral (5) → `N+10 sa d7 av tg`; `(sz kk sa ka : BitVec 64)` (6) → `(sa d7 : BitVec 64)
  (av tg : Int)`; every other `sz kk sa ka` (4) → `sa d7 av tg` (15 in all);
- the dispatcher: `goUj N` (3) → `goWv N+10`, `goRUj` (2) → `goRWv`, `jUj` (4) → `jWv`, `FatUj_subst` (6) → `FatWv_subst`, `vrunVJ`
  (6) → `vrunVW4`, `unfold TVdv` (5) → `unfold TVwg TWv`, `unfold dRet` (2) → `unfold dRetWv`;
- ADDENDUM 1 (after bf-893): `convert h2 using 1` (2) → `using 2`: W's call region is one `∗` deeper than D6's user_args, so the
  congruence to its contents is one level deeper;
- the names: d18F/d18T/d11V/d14V/nullV/d17V → w28F/w28T/w21V/w24V/nullW/w27V; the regions token-bounded (ua → call, Lu → Lc;
  fr, ff, Lf occur only in the triple and the section's variables, which become W's four regions); `dRet` leaves the SD open.
Refused if any D6 token survives. Comments keep D6's block numbers; W's are D6's + 10.
The RED file: w28T as `_vF` (the clear flag's return claimed NULL): exactly one error, at its `exact ret_rule'` line.
Under --in-tag the caller's pointer array holds TAGS, not addresses: the program is not byte-for-byte sudo's caller.
usage: python3 -I tools/mk_unesc_w_s3a.py OUTDIR   (writes OUTDIR/GreenUnescWJV2a.lean and OUTDIR/GreenUnescWJV2aRed.lean)"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SRC = 'Brownfield/GreenUnescD6CvJV2.lean'
B = r"(?<![A-Za-z0-9_'₀-₉.])%s(?![A-Za-z0-9_'₀-₉])"


def die(msg):
    sys.exit('REFUSED: ' + msg)


def sub_n(pat, rep, text, n, what, regex=False):
    if regex:
        new, k = re.subn(pat, rep, text)
    else:
        k = text.count(pat)
        new = text.replace(pat, rep)
    if k != n:
        die('%s: found %d, stated %d' % (what, k, n))
    return new


def main(argv):
    if len(argv) != 2:
        die('usage: mk_unesc_w_s3a.py OUTDIR')
    outs = [os.path.join(argv[1], n) for n in ('GreenUnescWJV2a.lean', 'GreenUnescWJV2aRed.lean')]
    for o in outs:
        if os.path.exists(o):
            die('%s exists' % o)
    src = open(os.path.join(ROOT, SRC), encoding='utf-8').read()
    a, b = src.index('section\nvariable {fr ua'), src.index('/-- DX2: the OUTER loop')
    c, d = src.index('/-- Block 13 (while.end)'), src.index('/-- Block 17 (for.end)')
    if not a < c < d < b:
        die('the section, d13V and d17V are not in the stated order')
    t = src[a:c] + src[d:b] + 'end\n'
    W = 'NewArgv call s1 s2 La Lc L1 L2 fa f1 f2'
    t = sub_n('variable {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int}',
              'variable {NewArgv call s1 s2 : Int} {La Lc L1 L2 : Nat} {fa f1 f2 fu : Int → Int}', t, 1, 'section variables')
    t = sub_n('TVdv fr ua Lf Lu ff', 'TVwg ' + W, t, 7, 'TVdv phrase')
    t = sub_n(r'(\d+) sz kk sa ka', lambda m: '%d sa d7 av tg' % (int(m.group(1)) + 10), t, 5, 'block numeral', True)
    t = sub_n('(sz kk sa ka : BitVec 64)', '(sa d7 : BitVec 64) (av tg : Int)', t, 6, 'slot binders')
    t = sub_n('sz kk sa ka', 'sa d7 av tg', t, 4, 'slot arguments')   # 15 = 5 (numerals) + 6 (binders) + 4
    t = sub_n(r'goUj (\d+)', lambda m: 'goWv %d' % (int(m.group(1)) + 10), t, 3, 'goUj', True)
    t = sub_n('unfold TVdv', 'unfold TVwg TWv', t, 5, 'unfold TVdv')
    t = sub_n('unfold dRet', 'unfold dRetWv', t, 2, 'unfold dRet')
    # ADDENDUM 1 (bf-893): W's precondition has four regions, so call's contents sit one `∗` deeper than user_args's in D6's two;
    # the same congruence (to the contents function) is depth 2, not 1 (at depth 1 the funext variable is a Store).
    t = sub_n('convert h2 using 1', 'convert h2 using 2', t, 2, 'convert depth')
    for x, y, n in (('goRUj', 'goRWv', 2), ('jUj', 'jWv', 4), ('FatUj_subst', 'FatWv_subst', 6), ('vrunVJ', 'vrunVW4', 6),
                    ('d18F', 'w28F', None), ('d18T', 'w28T', None), ('d11V', 'w21V', None), ('d14V', 'w24V', None),
                    ('nullV', 'nullW', None), ('d17V', 'w27V', None), ('ua', 'call', None), ('Lu', 'Lc', None)):
        k = len(re.findall(B % re.escape(x), t))
        if n is not None and k != n:
            die('%s: found %d, stated %d' % (x, k, n))
        t = re.sub(B % re.escape(x), y, t)
    for x in ('TVdv', 'goUj', 'goRUj', 'jUj', 'FatUj', 'vrunVJ', 'd18F', 'd18T', 'd11V', 'd14V', 'nullV', 'd17V', 'dRet', 'sz',
              'kk', 'ka', 'fr', 'ff', 'Lf', 'ua', 'Lu', 'sD'):
        if re.search(B % re.escape(x), t):
            die('D6 token %s survives' % x)
    opens = src[src.index('open VIRC VIRL1 VIRL2'):src.index('\n\n', src.index('open VIRC VIRL1 VIRL2'))]
    opens = sub_n('open Brownfield.SD (Seg dRet hOfP joinS put_last vOfP)', 'open Brownfield.SD (Seg hOfP joinS put_last vOfP)',
                  opens, 1, 'SD open')
    decl = ('  DECLARED: under --in-tag the caller\'s pointer array holds TAGS (0 NULL, j the caller\'s string s_j), not addresses, so\n'
            '  the program is not byte-for-byte sudo\'s caller.')
    tvwg = ('/-- The value triple from block n\'s entry with from\'s TAG tg (any: it is 0 after the last argument), in D6\'s TVdv\'s\n'
            '  argument order with the tag after av: W\'s TWv. -/\n'
            'def TVwg (NewArgv call s1 s2 : Int) (La Lc L1 L2 : Nat) (fa f1 f2 : Int → Int) (v0 : Atom₂) (hU : Int → Int) (n : Nat)\n'
            '    (sa d7 : BitVec 64) (av tg t o r : Int) (fl : Bool) (g : Int → Int) : Prop :=\n'
            '  TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hU n sa d7 av t o r fl tg g\n\n')
    head = ('/-\n  STATUS-vir row 823 S3a (PREDICTIONS-UNESC-W-S3A; GENERATED by tools/mk_unesc_w_s3a.py, do not edit): the TAG-INDEPENDENT\n'
            '  block lemmas of sudo 1.9.5p2\'s set_cmnd W twin\'s outer loop, PORTED from %s (d18F, d18T, d11V, d14V, nullV, d17V)\n'
            '  with the SAME tactic text under S2a\'s map: W\'s blocks 28 (the return, NULL and not), 21 and 24 (`return NULL`), 27\n'
            '  (`*--to = \'\\0\'`, then the return) and the NULL lemma; W\'s block = D6\'s + 10 (comments keep D6\'s numbers). D6\'s d13V crosses\n'
            '  W\'s DIFF block for.inc52 and is S3b\'s.\n%s\n-/\n'
            'import Brownfield.GreenUnescD6V2\nimport Brownfield.GreenUnescWJV1\n\nnamespace Brownfield.WV\n%s\n\n' % (SRC, decl, opens))
    main_txt = head + tvwg + t + '\nend Brownfield.WV\n\n' + ''.join(
        '#print axioms Brownfield.WV.%s\n' % n for n in ('w28F', 'w28T', 'w21V', 'w24V', 'nullW', 'w27V'))
    m = re.search(r'/-- Block 18 with the flag clear.*?\n  exact ret_rule\' rfl \(fun _ h => ⟨rfl, h⟩\)\n', t, re.S)
    if not m:
        die('w28T not found in the port')
    w28 = m.group(0).replace('theorem w28T ', 'theorem w28T_vF ')
    w28 = sub_n('TVwg ' + W + ' vT g 28', 'TVwg ' + W + ' vF g 28', w28, 1, 'w28T result')
    sec = t[:t.index('\n', t.index('variable'))]
    red = ('/-\n  STATUS-vir row 823 S3a (PREDICTIONS-UNESC-W-S3A; GENERATED by tools/mk_unesc_w_s3a.py, do not edit): the RED file. w28T\n'
           '  as `_vF`: the clear flag\'s return claimed NULL; exactly one error, at its `exact ret_rule\'` line.\n%s\n-/\n'
           'import Brownfield.GreenUnescWJV2a\n\nnamespace Brownfield.WV\n%s\n\n%s\n\n%s\nend\n\nend Brownfield.WV\n'
           % (decl, opens, sec, w28))
    os.makedirs(argv[1], exist_ok=True)
    for path, txt in zip(outs, (main_txt, red)):
        with open(path, 'x', encoding='utf-8') as fh:
            fh.write(txt)
        print('wrote %s (%d B)' % (path, len(txt.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
