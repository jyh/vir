#!/usr/bin/env python3
"""mk_unesc_w_s2.py — STATUS-vir row 823 S2 (PREDICTIONS-UNESC-W-S2): the INNER copy loop of sudo 1.9.5p2's set_cmnd W twin
(blocks 13–22), PORTED from D6's hardened value proof (Brownfield/GreenUnescD6CvJV1.lean: H11dv, d9V, d10V, d3V) under
PRICE-UNESC-W-0B ADDENDUM 1's map (S2a: D6 b3–b12 = W b13–b22 up to the slot map and the tag dispatch), GENERATED so no tactic is
retyped. Once per TAG j (1: from reads s1, region 3; 2: from reads s2, region 4), the source's declarations from `def TVdv` to its
section's `end`, under these replacements, each refused unless found at its stated count:
- the triple: `TVdv fr ua Lf Lu ff` (10) → `TVw<j> NewArgv call s1 s2 La Lc L1 L2 fa f1 f2`, and `def TVdv`'s header → `TVw<j>`,
  W's `TWv` with from's tag fixed at j; `H11dv fr ua Lf Lu ff fu` (2) → `H21w<j> …` and its header;
- the slots (S2a's map): `hU N sz kk sa ka` (10) → `hU N+10 sa d7 av` (W's block = D6's + 10; size.addr → size, D6's size, k and
  k.addr have no W counterpart, W's d7 and av are frame); `(sz kk sa ka : BitVec 64)` (5) → `(sa d7 : BitVec 64) (av : Int)`;
  every other `sz kk sa ka` (21 in all) → `sa d7 av`;
- the dispatcher: `goUj N` (9) → `goWv N+10`, `jUj` → `jWv`, `FatUj_subst` → `FatWv_subst`, `vrunVJ` → `vrunVW4` (StepW4: the
  tag dispatch), `unfold TVdv` (3) → `unfold TVw<j> TWv`;
- the names: d9V → w19V<j>, d10V → w20V<j>, d3V → w13V<j>, H11dv → H21w<j>;
- the regions, token-bounded (no identifier character, subscript or ' on either side): fr → s<j>, ff → f<j>, Lf → L<j>, ua → call,
  Lu → Lc; the section's variables → W's four regions.
Refused if any D6 token (TVdv, H11dv, goUj, jUj, FatUj, vrunVJ, d9V, d10V, d3V, sz, kk, ka, fr, ff, Lf, ua, Lu) survives.
Comments keep D6's block numbers; W's are D6's + 10.
The RED file: w19V1 twice, as `_L2` (its range premise `o < L1` replaced by `o < L2`: from's probe reads s1, so the stepper's
range obligation must fail) and `_J` (`vrunVW4` replaced by StepJ's `vrunVJ`: no dispatch rule).
Under --in-tag the caller's pointer array holds TAGS, not addresses: the program is not byte-for-byte sudo's caller.
usage: python3 -I tools/mk_unesc_w_s2.py OUTDIR   (writes OUTDIR/GreenUnescWJV1.lean and OUTDIR/GreenUnescWJV1Red.lean)"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SRC = 'Brownfield/GreenUnescD6CvJV1.lean'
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


def port(body, j):
    s, f, L = 's%d' % j, 'f%d' % j, 'L%d' % j
    W = 'NewArgv call s1 s2 La Lc L1 L2 fa f1 f2'
    t = body
    hdr_tv = 'def TVdv (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (v0 : Atom₂) (hU : Int → Int) (n : Nat) (sz kk sa ka : BitVec 64)\n    (t o r : Int) (fl : Bool) (g : Int → Int) : Prop :=\n  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatUj (sD n sz kk sa ka t o r ua fr fl)) (PostV fr ua Lf Lu ff v0 hU)'
    new_tv = ('def TVw%d (NewArgv call s1 s2 : Int) (La Lc L1 L2 : Nat) (fa f1 f2 : Int → Int) (v0 : Atom₂) (hU : Int → Int) (n : Nat)\n'
              '    (sa d7 : BitVec 64) (av t o r : Int) (fl : Bool) (g : Int → Int) : Prop :=\n'
              '  TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hU n sa d7 av t o r fl %d g' % (j, j))
    t = sub_n(hdr_tv, new_tv, t, 1, 'def TVdv')
    t = sub_n('/-- The value triple from block n\'s entry over D6\'s term, with user_args\'s contents g. -/',
              '/-- The value triple from block n\'s entry with from\'s TAG %d (from reads %s), in D6\'s TVdv\'s argument order: W\'s TWv. -/' % (j, s),
              t, 1, 'TVdv docstring')
    t = sub_n('def H11dv (fr ua : Int) (Lf Lu : Nat) (ff fu : Int → Int)',
              'def H21w%d (NewArgv call s1 s2 : Int) (La Lc L1 L2 : Nat) (fa f1 f2 fu : Int → Int)' % j, t, 1, 'def H11dv')
    t = sub_n('TVdv fr ua Lf Lu ff', 'TVw%d %s' % (j, W), t, 10, 'TVdv phrase')
    t = sub_n('H11dv fr ua Lf Lu ff fu', 'H21w%d %s fu' % (j, W), t, 2, 'H11dv phrase')
    t = sub_n(r'hU (\d+) sz kk sa ka', lambda m: 'hU %d sa d7 av' % (int(m.group(1)) + 10), t, 10, 'block numeral', True)
    t = sub_n('(sz kk sa ka : BitVec 64)', '(sa d7 : BitVec 64) (av : Int)', t, 4, 'slot binders')
    t = sub_n('sz kk sa ka', 'sa d7 av', t, 5, 'slot arguments')   # 21 = 2 (def TVdv) + 10 (numerals) + 4 (binders) + 5
    t = sub_n(r'goUj (\d+)', lambda m: 'goWv %d' % (int(m.group(1)) + 10), t, 9, 'goUj', True)
    t = sub_n('unfold TVdv', 'unfold TVw%d TWv' % j, t, 3, 'unfold TVdv')
    t = sub_n('variable {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int}',
              'variable {NewArgv call s1 s2 : Int} {La Lc L1 L2 : Nat} {fa f1 f2 fu : Int → Int}', t, 1, 'section variables')
    for a, b, n in (('jUj', 'jWv', 10), ('FatUj_subst', 'FatWv_subst', 9), ('vrunVJ', 'vrunVW4', 9),
                    ('d9V', 'w19V%d' % j, None), ('d10V', 'w20V%d' % j, None), ('d3V', 'w13V%d' % j, None),
                    ('H11dv', 'H21w%d' % j, None), ('fr', s, None), ('ff', f, None), ('Lf', L, None), ('ua', 'call', None),
                    ('Lu', 'Lc', None)):
        k = len(re.findall(B % re.escape(a), t))
        if n is not None and k != n:
            die('%s: found %d, stated %d' % (a, k, n))
        t = re.sub(B % re.escape(a), b, t)
    for a in ('TVdv', 'H11dv', 'goUj', 'jUj', 'FatUj', 'vrunVJ', 'd9V', 'd10V', 'd3V', 'sz', 'kk', 'ka', 'fr', 'ff', 'Lf', 'ua', 'Lu', 'sD'):
        if re.search(B % re.escape(a), t):
            die('tag %d: D6 token %s survives' % (j, a))
    return t


def main(argv):
    if len(argv) != 2:
        die('usage: mk_unesc_w_s2.py OUTDIR')
    outs = [os.path.join(argv[1], n) for n in ('GreenUnescWJV1.lean', 'GreenUnescWJV1Red.lean')]
    for o in outs:
        if os.path.exists(o):
            die('%s exists' % o)
    src = open(os.path.join(ROOT, SRC), encoding='utf-8').read()
    a = src.index('/-- The value triple from block n\'s entry over D6\'s term')
    b = src.index('\nend\n', src.index('theorem d3V')) + len('\nend\n')
    body = src[a:b]
    opens = src[src.index('open VIRC VIRL1 VIRL2'):src.index('\n\n', src.index('open VIRC VIRL1 VIRL2'))]
    opens = sub_n('open Brownfield.SD (NoZr sD)', 'open Brownfield.SD (NoZr)', opens, 1, 'SD open')
    decl = ('  DECLARED: under --in-tag the caller\'s pointer array holds TAGS (0 NULL, j the caller\'s string s_j), not addresses, so\n'
            '  the program is not byte-for-byte sudo\'s caller.')
    head = ('/-\n  STATUS-vir row 823 S2 (PREDICTIONS-UNESC-W-S2; GENERATED by tools/mk_unesc_w_s2.py, do not edit): the INNER copy loop of\n'
            '  sudo 1.9.5p2\'s set_cmnd W twin (blocks 13–22), PORTED from %s (H11dv, d9V, d10V, d3V) under PRICE-UNESC-W-0B\n'
            '  ADDENDUM 1\'s map with the SAME tactic text: once for from\'s TAG 1 (s1, region 3) and once for TAG 2 (s2, region 4); W\'s block\n'
            '  = D6\'s + 10 (comments keep D6\'s numbers); the tag dispatch steps by StepW4 (`vrunVW4`). `w13V<j>`: the inner loop at block 13\n'
            '  with the value invariant, by strong induction on z − o; `H21w<j>`: block 21 (NULL at t = D) as a hypothesis, as D6 left H11dv.\n%s\n-/\n'
            'import Brownfield.GreenUnescD6V1\nimport Brownfield.GreenUnescWJ\n\nnamespace Brownfield.WV\n%s\n\n' % (SRC, decl, opens))
    p1, p2 = port(body, 1), port(body, 2)
    main_txt = head + p1 + '\n' + p2 + '\nend Brownfield.WV\n\n' + ''.join(
        '#print axioms Brownfield.WV.%s%d\n' % (n, j) for j in (1, 2) for n in ('w20V', 'w13V'))
    # the red: w19V1 twice
    m = re.search(r'/-- Block 9 \(if\.then\).*?\n  exact jWv H rfl rfl\n', p1, re.S)
    if not m:
        die('w19V1 not found in the port')
    w19 = m.group(0)
    rL = sub_n('(hoL : o < L1)', '(hoL : o < L2)', w19.replace('theorem w19V1 ', 'theorem w19V1_L2 '), 1, 'w19V1 range')
    rJ = sub_n('vrunVW4', 'vrunVJ', w19.replace('theorem w19V1 ', 'theorem w19V1_J '), 1, 'w19V1 stepper')
    sec = p1[p1.index('section\nvariable'):p1.index('\n', p1.index('section\nvariable') + 9)]
    red = ('/-\n  STATUS-vir row 823 S2 (PREDICTIONS-UNESC-W-S2; GENERATED by tools/mk_unesc_w_s2.py, do not edit): the RED file. w19V1\n'
           '  (from\'s probe through the tag dispatch, tag 1) as `_L2` (its range premise on s2\'s length, not s1\'s: the probe reads s1)\n'
           '  and `_J` (StepJ\'s `vrunVJ`, no dispatch rule).\n%s\n-/\nimport Brownfield.GreenUnescWJV1\n\nnamespace Brownfield.WV\n%s\n\n'
           '%s\n\n%s\n%s\nend\n\nend Brownfield.WV\n' % (decl, opens, sec, rL, rJ))
    os.makedirs(argv[1], exist_ok=True)
    for path, t in zip(outs, (main_txt, red)):
        with open(path, 'x', encoding='utf-8') as fh:
            fh.write(t)
        print('wrote %s (%d B)' % (path, len(t.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
