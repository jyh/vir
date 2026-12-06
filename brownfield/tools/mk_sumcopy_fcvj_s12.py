"""STATUS-vir row 743 stages 1+2 (PREDICTIONS-HARDENED-SJ-1): derive S2B/TypedSfj, StaticsSfj, EnvSfj, TransferSfj from TypedSf,
StaticsSf, EnvSf, TransferSf by ORDERED renames (every token each rename touches is printed), one provenance line per file, and NO
proof edit: sum_copy's hardened claim is the plain one byte for byte (RESULTS-HARDENED-SJ-0b HT2), so the transfer carries it
unchanged. The plain family (`sf…`, `Γf`, `eTyF`, `ctlF_`, `ownF_`, `lift_tyF` in S2BS/S2BE) becomes `sfj…`, `Γsfj`, `eTySfj`,
`ctlSfj_`, `ownSfj_`, `lift_tySfj` (free in the tree, checked before the pin; `Γfj`/`eTyFj` are row 738's). Lines naming loads or
stores are printed for a read against the hardened term. Its own check: the derived text, every token mapped back through an
injective per-token inverse, differs from the source only in the provenance line (printed); no plain name survives.
Row 813 (PRICE-SUMCOPY-OUT ADDENDUM 1): the claims now differ in ONE place. The plain Transfer post names the frame's contents
`SF.cpyF f p pb (min n 16) g`; the hardened frame enters the loop filled with −1, so TransferSfj's names `(SFJ.neg16 pb g)` as
the base (one asserted statement edit, no proof edit; the self-check prints that line too).
usage: python3 -I tools/mk_sumcopy_fcvj_s12.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/<name>.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
PLAIN = [('SumCopyFcvProbe', 'SumCopyFcvjProbe'), ('GreenSumCopyFcv', 'GreenSumCopyFcvJ'), ('tl_sum_copy_fcv', 'tl_sum_copy_fcvj'),
         ('S2B.TypedSf', 'S2B.TypedSfj'), ('S2B.StaticsSf', 'S2B.StaticsSfj'), ('eTyF', 'eTySfj'), ('ctlF_', 'ctlSfj_'),
         ('ownF_', 'ownSfj_'), ('lift_tyF', 'lift_tySfj')]
RX = [(re.compile(r"(?<![\w'₀-₉])SF\."), 'SFJ.'), (re.compile(r"(?<![\w'₀-₉.])Brownfield\.SF(?![\w'₀-₉])"), 'Brownfield.SFJ'),
      (re.compile(r"(?<![\w'₀-₉])Γf(?![\w'₀-₉])"), 'Γsfj'), (re.compile(r"(?<![\w'₀-₉])sf(?=[A-Z_])"), 'sfj')]


def ren(s):
    for old, new in PLAIN:
        s = s.replace(old, new)
    for rx, new in RX:
        s = rx.sub(new, s)
    return s


def stale(x):
    if any(t in x for t in ['SumCopyFcvProbe', 'TypedSf.', 'StaticsSf.', 'ctlF_', 'ownF_']):
        return True
    if ('GreenSumCopyFcv' in x and 'GreenSumCopyFcvJ' not in x) or ('tl_sum_copy_fcv' in x and 'fcvj' not in x):
        return True
    if ('eTyF' in x and 'eTyFj' not in x) or ('lift_tyF' in x):
        return True
    base = x.split('.')[-1]
    return x.startswith('SF.') or x == 'Brownfield.SF' or base == 'Γf' or re.match(r'sf[A-Z_]', base) is not None


for stem in ['Typed', 'Statics', 'Env', 'Transfer']:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%sSf.lean' % stem)).read()
    print('%sSfj.lean' % stem)
    toks = sorted(set(TOK.findall(src)))
    changed = sorted({(x, ren(x)) for x in toks if ren(x) != x})
    print('  tokens renamed: %d %s' % (len(changed), ' '.join('%s→%s' % c for c in changed)[:900]))
    t = ren(src)
    if stem == 'Typed':   # the docstring's store count, read against the hardened term (17 stores: T's 16-cell fill + the copy's)
        old = '(the store into the frame included)'
        assert t.count(old) == 1, 'SY2 anchor'
        t = t.replace(old, "(the copy's store into the frame and T's 16 poison-fill stores included)")
    if stem == 'Transfer':   # row 813: greenFc's hardened post is over the FILLED frame (GreenSumCopyFcvJ's neg16)
        old = '(SFJ.cpyF f p pb (min n 16) g)'
        assert t.count(old) == 1, 'row 813 anchor'
        t = t.replace(old, '(SFJ.cpyF f p pb (min n 16) (SFJ.neg16 pb g))')
    left =sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (stem, left)
    for ln in t.splitlines():
        if re.search(r'\b(loads?|stores?)\b', ln):
            print('  NOTE a line naming loads/stores (read it against the hardened term):', ln.strip()[:130])
    prov = ('  [row 743 stages 1+2, PREDICTIONS-HARDENED-SJ-1: DERIVED from %sSf.lean by ordered renames for the HARDENED '
            '(`--movechk --poison-join --movechk-formed`) sum_copy; no proof edit%s]\n'
            % (stem, '; row 813: the frame\'s base is the filled `SFJ.neg16 pb g`' if stem == 'Transfer' else ''))
    assert t.startswith('/-\n')
    t = '/-\n' + prov + t[3:]
    inv = {}
    for x in toks:
        y = ren(x)
        assert inv.setdefault(y, x) == x, ('rename not injective', y, inv[y], x)
    back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
    d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
         if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
    print('  self-check: %d changed line(s) after mapping names back' % len(d))
    for l in d:
        print('   ', l[:140])
    open(os.path.join(out_dir, '%sSfj.lean' % stem), 'x').write(t)
