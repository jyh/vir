"""STATUS-vir row 748, adler32_z's HARDENED stages 1+2 and 3 (PREDICTIONS-HARDENED-AJ-1): derive S2B/TypedAvj, StaticsAvj,
EnvAvj, TransferAvj, SrcAvj and SrcTypedAvj from TypedAv … SrcTypedAv (stage 3 from tools/SrcAv.lean.template, SrcAv's own
source) by TOKEN-LEVEL renames (tools/mk_adler_cvj.py's family, plus the typed names that carry no family token: `Γa`, `eTyA`,
`lift_tyA`, `ctlA_`, `ownA_`, `SRCA`, and SrcAv's local macros `vstepRSA`/`vrunRSA`; every token a rule touches is printed; none
renamed twice; the stale check is by pattern), one provenance line per file, and the hand edits below (each anchor at its stated
count):
  - EnvAvj IMPORTS EnvAv's generic `envRel_cap1` instead of redeclaring it (EnvKj's precedent, row 735);
  - TransferAvj: `hbyte` on avj_value_typed, passed to adler_cvj_value;
  - SrcAvj: `import Brownfield.S2B.StepJ`; `vrunRSNJ` for `vrunRSN` (32); the local `vstepRSAJ` over `vstepRSNJ` (defined in
    SrcAv and used 0 times there, kept for the text's shape); each DO16 part's hand `iterate 22 (vstepRSN; …)` becomes
    `iterate N (vstepRSNJ; …)` with N DERIVED below; the six cut points DERIVED from the term (each round of a DO16 block grows by
    its one statement, 6 → 7 spine bindings; the plain cuts scale by 7/6), each spliced tail taken whole from
    tools/split_block_cv.py on TL_adler_cvj with its LIVE line checked against the plain's shape; the cut docstrings' numbers;
    with --budget N --reading R DECL (repeatable), one DISCLOSED `set_option maxHeartbeats N in` before DECL's docstring.
N: a plain round is 6 in-range steps (`letE (ret cap)`, the load, ofInt, zext, two adds); a poison statement adds 4 (`srcR_pj`,
then its else arm's `letE (ret k)`, its load at −1 and its `ret`, which `srcR_ret` closes), so a round is 10, and a part walks 4
rounds less the 2 adds `srcR_mopA` erases: 38, against the plain's 22 = 4·6 − 2 (the same formula, asserted).
usage: python3 -I tools/mk_adler_cvj_s123.py [--budget N --reading R DECL]... BROWNFIELD_DIR OUT_DIR
       (OUT_DIR/<name>.lean opened 'x'; OUT_DIR is the S2B directory or a scratch one)"""
import difflib
import os
import re
import subprocess
import sys

args = sys.argv[1:]
budgets = []
while args[:1] == ['--budget']:
    budgets.append((args[1], args[3], args[4]))
    args = args[5:]
src_dir, out_dir = args
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
WHOLE = [('GreenAdlerCv', 'GreenAdlerCvJ'), ('AdlerCvProbe', 'AdlerCvjProbe'), ('tl_adler_cv', 'tl_adler_cvj'),
         ('adler_cv_', 'adler_cvj_')]
RULES = [(re.compile(r'Av(?![a-z])'), 'Avj'), (re.compile(r'(?<![a-z])av(?![a-z])'), 'avj'),
         (re.compile(r'AV(?![A-Za-z0-9])'), 'AVJ'), (re.compile(r'Γa(?![A-Za-z0-9_])'), 'Γaj'),
         (re.compile(r'SRCA(?![A-Z])'), 'SRCAJ'),
         (re.compile(r'eTyA(?![A-Za-z0-9_])'), 'eTyAj'), (re.compile(r'lift_tyA(?![A-Za-z0-9_])'), 'lift_tyAj'),
         (re.compile(r'(ctl|own)A_'), r'\1Aj_'), (re.compile(r'(vstep|vrun)RSA(?![A-Za-z])'), r'\1RSAJ')]
HB = '(hbyte : ∀ i : Int, 0 ≤ i → i < (L : Int) → 0 ≤ f (b + i) ∧ f (b + i) ≤ 255)'
ROUND_PLAIN, POISON_STEPS, ROUNDS, ERASED = 6, 4, 4, 2
N_PLAIN = ROUNDS * ROUND_PLAIN - ERASED
N_HARD = ROUNDS * (ROUND_PLAIN + POISON_STEPS) - ERASED
assert N_PLAIN == 22, N_PLAIN


def ren_tok(x):
    if x.endswith('.py') or x.endswith('.lean') or x.endswith('.template'):
        return x
    for old, new in WHOLE:
        x = x.replace(old, new)
    for rx, new in RULES:
        x = rx.sub(new, x)
    return x


def stale(x):
    if x.endswith('.py') or x.endswith('.lean') or x.endswith('.template'):
        return False
    return bool(re.search(r'GreenAdlerCv(?!J)', x) or 'AdlerCvProbe' in x or re.search(r'tl_adler_cv(?!j)', x)
                or 'adler_cv_' in x or re.search(r'Av(?![a-z])', x) or re.search(r'(?<![a-z])av(?![a-z])', x)
                or re.search(r'AV(?![A-Za-z0-9])', x) or re.search(r'Γa(?![A-Za-z0-9_])', x) or re.search(r'SRCA(?![A-Z])', x)
                or re.search(r'eTyA(?![A-Za-z0-9_])', x) or re.search(r'lift_tyA(?![A-Za-z0-9_])', x)
                or re.search(r'(ctl|own)A_', x) or re.search(r'(vstep|vrun)RSA(?![A-Za-z])', x))


def edit(text, old, new, count):
    n = text.count(old)
    assert n == count, 'edit anchor occurs %d times (expected %d): %r' % (n, count, old[:90])
    return text.replace(old, new)


def budget_anchor(text, decl):
    i = text.index('\ntheorem %s ' % decl)
    assert text.count('\ntheorem %s ' % decl) == 1
    pre = text[:i + 1]
    j = pre.rindex('\n/--') + 1 if pre.endswith('-/\n') else i + 1
    return text[j:text.index('\n', j) + 1]


EDITS = {
    'TypedAv': [], 'StaticsAv': [], 'SrcTypedAv': [],
    'EnvAv': [('import Brownfield.S2B.EnvCv\n', 'import Brownfield.S2B.EnvAv\n', 1),
              ('`EnvRel` is ONE `VRel.cap`, by the generic `envRel_cap1` below;',
               '`EnvRel` is ONE `VRel.cap`, by EnvAv\'s generic `envRel_cap1` (imported, not copied);', 1),
              ('/-- EnvRel for ONE cap parameter, at ANY table and layout (generic: names no program). EnvCv\'s `envRel_cap2` with its second\n'
               '    `VRel.cap` dropped. -/\n'
               'theorem envRel_cap1 {T : Table} {lay : Int → W} {σ : Store} {p : Int} {n : Nat} (hp : σ.R.lookup p = some n) :\n'
               '    VIRC.B.EnvRel T lay σ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) [lay p, BitVec.ofNat 64 n] := by\n'
               '  have h := VIRC.B.EnvRel.cons (T := T) (lay := lay) (VIRC.B.VRel.cap (T := T) (lay := lay) hp) .nil\n'
               '  simpa [valOf, tcap] using h\n\n', '', 1),
              ('#print axioms Brownfield.S2BE.envRel_cap1\n', '', 1)],
    'TransferAv': [('theorem avj_value_typed (adler b : Int) (L : Nat) (f : Int → Int) (len : Nat)',
                    'theorem avj_value_typed (adler b : Int) (L : Nat) (f : Int → Int)\n    ' + HB + '\n    (len : Nat)', 1),
                   ('AVJ.adler_cvj_value adler b L f len', 'AVJ.adler_cvj_value adler b L f hbyte len', 1)],
}
NOTE = {'TransferAv': '; then by hand: `hbyte` in the value theorem, passed to adler_cvj_value',
        'EnvAv': '; then by hand: EnvAv\'s generic `envRel_cap1` imported, not redeclared',
        'SrcAv': ('; then by hand: `vrunRSNJ` (StepJ) for `vrunRSN`, each DO16 part\'s `iterate %d` for `iterate %d`, the six cuts'
                  ' re-derived and spliced by tools/split_block_cv.py' % (N_HARD, N_PLAIN))}

# ---- stage 3's template: the cut points, derived ----
TL = os.path.join(src_dir, 'Brownfield', 'TL_adler_cvj.lean')
PH = re.compile(r'@TAIL (\d+) (\d+) (LIVE [^@]+)@')


def hard_cut(blk, k):
    head = 1 if blk == 24 else 0  # block 24's binding 0 (len − 16) precedes its rounds
    rounds, rem = divmod(k - head, ROUND_PLAIN)
    assert rem == 0, (blk, k)
    return head + rounds * (ROUND_PLAIN + 1)


def shape(live, k):
    """The LIVE line relative to its cut k: each free index ≥ 2 as k+d, each binding but binding 0 as its distance back from k
    (the plain's: the two newest bindings at 0 and 1, [binding 0 at k,] the state, the fix atom)."""
    out = []
    for t in live.split()[1:]:
        p, lab = t.split(':')
        pos = p if int(p) < 2 else 'k%+d' % (int(p) - k)
        if lab.startswith('binding') and lab != 'binding0':
            lab = 'k-%d' % (k - int(lab[len('binding'):]))
        out.append((pos, lab))
    return out


def splice(s):
    n = 0
    for m in list(PH.finditer(s)):
        blk, k, live = int(m.group(1)), int(m.group(2)), m.group(3).strip()
        hk = hard_cut(blk, k)
        r = subprocess.run([sys.executable, '-I', os.path.join(src_dir, 'tools', 'split_block_cv.py'), TL, str(blk), str(hk)],
                           capture_output=True, text=True)
        assert r.returncode == 0, ('split_block_cv', blk, hk, r.returncode, r.stderr)
        lines = r.stdout.rstrip('\n').split('\n')
        got = [l for l in lines if l.startswith('LIVE ')]
        txt = [l for l in lines if l.startswith('TEXT ')]
        assert len(got) == 1 and len(txt) == 1, (blk, hk)
        assert shape(got[0], hk) == shape(live, k), ('LIVE shape', blk, hk, got[0], live)
        print('  cut %d @%d -> @%d: %s' % (blk, k, hk, got[0]))
        s = s.replace(m.group(0), txt[0][len('TEXT '):], 1)
        s = edit(s, 'T\'s block %d after %d bindings' % (blk, k), 'T\'s block %d after %d bindings' % (blk, hk), 1)
        s = edit(s, 'GENERATED by tools/split_block_cv.py %d %d.' % (blk, k),
                 'GENERATED by tools/split_block_cv.py %d %d (on TL_adler_cvj).' % (blk, hk), 1)
        n += 1
    assert n == 6 and '@TAIL' not in s, n
    return s


SRC_EDITS = [('import Brownfield.GreenAdlerCvJ\n', 'import Brownfield.GreenAdlerCvJ\nimport Brownfield.S2B.StepJ\n', 1),
             ('vrunRSN FatAvj_subst', 'vrunRSNJ FatAvj_subst', 32),
             ('  | vstepRSN)\n', '  | vstepRSNJ)\n', 1),
             ("/-- SrcRN's vstepRSN with the erasure tried first", "/-- (row 748: over StepJ's `vstepRSNJ`; used 0 times, as SrcAv's "
              "`vstepRSA`) SrcRN's vstepRSN with the erasure tried first", 1),
             ('iterate %d (vstepRSN; (try vnorm FatAvj_subst))' % N_PLAIN,
              'iterate %d (vstepRSNJ; (try vnorm FatAvj_subst))' % N_HARD, 6)]

for stem in ['TypedAv', 'StaticsAv', 'EnvAv', 'TransferAv', 'SrcAv', 'SrcTypedAv']:
    path = (os.path.join(src_dir, 'tools', 'SrcAv.lean.template') if stem == 'SrcAv'
            else os.path.join(src_dir, 'Brownfield/S2B/%s.lean' % stem))
    src = open(path).read()
    out_name = ren_tok(stem)
    print('%s.lean (from %s)' % (out_name, os.path.basename(path)))
    touched = {}

    def sub(m):
        y = ren_tok(m.group(0))
        if y != m.group(0):
            touched[m.group(0)] = y
        return y
    t = TOK.sub(sub, src)
    print('  %d tokens renamed: %s' % (len(touched), sorted(touched)))
    again = sorted({x for x in TOK.findall(t) if ren_tok(x) != x and x not in touched.values()})
    assert not again, (stem, 'would rename again', again)
    left = sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (stem, left)
    for old, new, n in (SRC_EDITS if stem == 'SrcAv' else EDITS[stem]):
        t = edit(t, old, new, n)
    if stem == 'SrcAv':
        t = splice(t)
        for bud, reading, decl in budgets:
            a = budget_anchor(t, decl)
            print('  budget on %s, anchor %r' % (decl, a[:90]))
            t = edit(t, a, '-- row 748 (AJ-1): a disclosed budget, measured need %s\nset_option maxHeartbeats %s in\n' % (reading, bud)
                     + a, 1)
    prov = ('  [row 748 adler stages 1-3, PREDICTIONS-HARDENED-AJ-1: DERIVED from %s by token renames for the HARDENED '
            '(`--cap-var --poison-join`) term%s]\n' % (os.path.basename(path), NOTE.get(stem, '')))
    assert t.startswith('/-\n')
    t = '/-\n' + prov + t[3:]
    if stem == 'SrcAv':
        t = ('-- GENERATED by tools/mk_adler_cvj_s123.py from tools/SrcAv.lean.template (six tails spliced from tools/split_block_cv.py '
             'on TL_adler_cvj). Do not edit; regenerate.\n') + t
    inv = {}
    for a, b in touched.items():
        assert inv.setdefault(b, a) == a, ('rename not injective', b)
    back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
    d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
         if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
    print('  self-check: %d changed line(s) after mapping names back' % len(d))
    for l in d[:6]:
        print('   ', l[:150])
    open(os.path.join(out_dir, '%s.lean' % out_name), 'x').write(t)
