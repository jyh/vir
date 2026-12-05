"""STATUS-vir row 743 stage 3 (PREDICTIONS-HARDENED-SJ-2): derive S2B/SrcSfj and SrcTypedSfj from SrcSf and SrcTypedSf by ORDERED
renames (each prints its tokens; no plain name survives) and EXACT hand edits (each anchor counted). Namespace SRCF → SRCSFJ (SRCFJ is
row 738's; SRCSFJ free in the tree), SF → SFJ, the sum_copy family sf/Γf/eTyF → sfj/Γsfj/eTySfj, the modules and the TL term. The
plain in-range proof steps each block BY HAND with a counted `vstepRS` sequence, so:
  - y4R (block 4): its 15 steps are, in order, sext, toIntS, letRet, LOAD src[i], ofInt8, sext, toIntS, toIntU8, letRet, STORE
    buf[i], sext, toIntS, letRet, LOAD buf[i], ofInt8 (loopF's step list); T's poison statement follows each LOAD, so after the
    4th and the 14th step: ONE `srcR_pj` step (StepJ), its test in range by `hinr`, its else branch (the load at −1) closed by
    `vrunRSNJ`; then the plain sequence continues;
  - y0R (block 0): T's poison fill opens the block (16 × a cap-var `letE (ret cap)` and a store of −1): 32 `vstepRS` steps
    before the plain `16 < n` test.
usage: python3 -I tools/mk_sumcopy_fcvj_s3.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
PLAIN = [('GreenSumCopyFcv', 'GreenSumCopyFcvJ'), ('tl_sum_copy_fcv', 'tl_sum_copy_fcvj'), ('S2B.SrcSf', 'S2B.SrcSfj'),
         ('S2B.TransferSf', 'S2B.TransferSfj'), ('eTyF', 'eTySfj')]
RX = [(re.compile(r"(?<![\w'₀-₉])SRCF(?=\.|\s|$)"), 'SRCSFJ'), (re.compile(r"(?<![\w'₀-₉])SF\."), 'SFJ.'),
      (re.compile(r"(?<![\w'₀-₉.])Brownfield\.SF(?![\w'₀-₉.])"), 'Brownfield.SFJ'),
      (re.compile(r"(?<![\w'₀-₉])Brownfield\.SRCF(?![\w'₀-₉])"), 'Brownfield.SRCSFJ'),
      (re.compile(r"(?<![\w'₀-₉])Γf(?![\w'₀-₉])"), 'Γsfj'), (re.compile(r"(?<![\w'₀-₉])sf(?=[A-Z_])"), 'sfj')]
STEP = '  (vstepRS; try vnorm FatF_subst)\n'
PJ = ("  -- row 743: T's poison statement after the load: one srcR_pj step (its test in range; its else branch, the load at −1,\n"
      "  -- by vrunRSNJ), then the plain sequence\n"
      "  refine Brownfield.SR.srcR_pj (by hinr [Atom.InR₂]) (by vrunRSNJ FatF_subst) ?_\n"
      "  try vnorm FatF_subst\n")


def ren(s):
    for old, new in PLAIN:
        s = s.replace(old, new)
    for rx, new in RX:
        s = rx.sub(new, s)
    return s


def edit(text, old, new, count=1):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


for stem in ['Src', 'SrcTyped']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sSf.lean' % stem)).read()
    print('%sSfj.lean' % stem)
    toks = sorted(set(TOK.findall(src)))
    changed = sorted({(x, ren(x)) for x in toks if ren(x) != x})
    print('  tokens renamed: %d %s' % (len(changed), ' '.join('%s→%s' % c for c in changed)[:700]))
    t = ren(src)
    for x in set(TOK.findall(t)):
        b = x.split('.')[-1]
        assert not (x.startswith('SF.') or x in ('Brownfield.SF', 'Brownfield.SRCF', 'SRCF') or x.startswith('SRCF.') or b == 'Γf'
                    or re.match(r'sf[A-Z_]', b) or ('GreenSumCopyFcv' in x and 'FcvJ' not in x) or ('eTyF' in x and 'eTyFj' not in x)
                    or ('SrcSf' in x and 'SrcSfj' not in x) or ('TransferSf' in x and 'TransferSfj' not in x)), (stem, x)
    if stem == 'Src':
        t = edit(t, 'import Brownfield.GreenSumCopyFcvJ\n', 'import Brownfield.GreenSumCopyFcvJ\nimport Brownfield.S2B.StepJ\n')
        a = t.index('theorem y4R ')
        b = t.index("  rename_i n1 σ' hσ' n2\n", a)
        seg = t[a:b]
        assert seg.count(STEP) == 15, seg.count(STEP)
        i0 = seg.index(STEP)
        assert seg[i0:i0 + 15 * len(STEP)] == STEP * 15
        seg = seg[:i0] + STEP * 4 + PJ + STEP * 10 + PJ + STEP + seg[i0 + 15 * len(STEP):]
        t = t[:a] + seg + t[b:]
        t = edit(t, '  refine goF 0 rfl rfl rfl ?_\n  vnorm FatF_subst\n  refine srcR_mop (vs := [b32 16, b32 n])',
                 "  refine goF 0 rfl rfl rfl ?_\n  vnorm FatF_subst\n"
                 "  -- row 743: T's poison fill opens block 0: 16 × (the cap-var letE (ret cap), a store of −1), 32 steps\n"
                 + STEP * 32
                 + "  -- SJ-2b: the run's store is now the 16th store's (bf-548: the jumps named the entry store σ)\n"
                 + '  rename_i σf hσf\n'
                 + '  refine srcR_mop (vs := [b32 16, b32 n])')
        t = edit(t, '    exact jF (y1R R p pb n n 0 0 σ hσ) rfl rfl\n', '    exact jF (y1R R p pb n n 0 0 σf hσf) rfl rfl\n')
        t = edit(t, '    exact jF (y2R R p pb n n hn1 (by omega) 0 0 σ hσ) rfl rfl\n',
                 '    exact jF (y2R R p pb n n hn1 (by omega) 0 0 σf hσf) rfl rfl\n')
    prov = ('  [row 743 stage 3, PREDICTIONS-HARDENED-SJ-2: DERIVED from %sSf.lean by tools/mk_sumcopy_fcvj_s3.py for the HARDENED sum_copy%s]\n'
            % (stem, ': two srcR_pj steps in y4R, 32 fill steps in y0R' if stem == 'Src' else '; renames only'))
    assert t.startswith('/-\n')
    t = '/-\n' + prov + t[3:]
    print('  srcR_pj steps: %d; vstepRS lines: %d (plain %d)' % (t.count('srcR_pj (by hinr'), t.count(STEP), src.count(STEP)))
    open(os.path.join(out_dir, '%sSfj.lean' % stem), 'x').write(t)
