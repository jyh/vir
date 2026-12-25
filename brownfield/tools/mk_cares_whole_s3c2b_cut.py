#!/usr/bin/env python3
"""mk_cares_whole_s3c2b_cut.py — STATUS-vir row 801 stage S3c-2b, ARM B (the fork on the bus @129,805,276): blocks 46 and 51 of the
whole at stage 3 CUT into declarations that each fit the default heartbeat budget, so the two disclosed budgets of ARM A
(SrcWj4.lean at a8f8ad0: w46R 1,000,000, w51R 800,000) go, and no statement changes.

usage: python3 -I tools/mk_cares_whole_s3c2b_cut.py --probe [--only K] [--name NAME] [--outdir DIR]
         writes DIR/attempts/NAME.lean (default SrcWj4CutProbe): every piece of block K (default both) under `#count_heartbeats in`
         with a bounded 3,000,000 budget (Elab.async false, debug.skipKernelTC: elaboration only), in a probe namespace. NOT of record.
       python3 -I tools/mk_cares_whole_s3c2b_cut.py --record --outdir DIR      (DIR must not be this repo: a DRY run)
         writes DIR/Brownfield/S2B/SrcWj4.lean (the record, replacing ARM A's: copied over by hand after the diff is read) and
         DIR/attempts/SrcWj4CutRed.lean (the red), each opened 'x'.

How a cut works (the z24/s4 pattern of SrcAvj/SrcCvj, card block-cut-tail): a PIECE states that the block's suffix at a PATH is in
range, `∀ σ, σ.R = R → SrcInRange (substSeqW [sW k …, FatWj] (raiseT tail), σ)`, where `tail` is the suffix as Lean `Code` text
from tools/split_block_path.py (T's block, its guard's arm, N spine bindings; free indices renumbered: 0 the state, 1 the fix atom).
A piece walks its stretch with SrcGc's stepper, one `any_goals` round per spine binding or decided guard, then BRIDGES to the next
piece: `have h := next …; simp only [substSeqW, tail, WJ.sW, vnorm's set] at h; exact h _ (by assumption)`. The last piece walks to
the jumps. The head keeps the block lemma's statement (SRW … k …) and enters by `goRW`.
READ, never typed: SRW's and sW's binders (S2B/SrcWj0.lean, GreenCaresWholeJ.lean); each tail's LIVE and TEXT (split_block_path.py:
the generator REFUSES a cut whose LIVE is not exactly the state and the fix atom); each stretch's round count (from the path's
binding kinds; a gep-chain join's side goal, 3 rounds, must close before the stretch's cut, or it REFUSES); w46F's text and the three
statements (git a8f8ad0, ARM A; the record's statements must be byte-identical or it REFUSES); each piece's heartbeat reading (a
probe file and its log, matched by name and by the piece's text from `theorem` to its last line, or the piece has no reading).
The red: the record's block-51 chain whole, ONE change: t51c's guard reads q + 1 + 11 where T's reads q + 1 + 10. c51c still
holds of that tail (the guard is decided false either way); the bridge in c51b must refuse it, because the tail is no longer T's.
"""
import os
import re
import subprocess
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
SKEL = 'Brownfield/S2B/SrcWj0.lean'
TERM = 'Brownfield/TL_cares_whole_mcvj.lean'
ARMA = 'a8f8ad0'
ARMA_PATH = 'brownfield/Brownfield/S2B/SrcWj4.lean'
B61 = 2305843009213693952
VNORM = ('raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, Const.ofL1, Function.update_self, ↓reduceIte, '
         'Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, WJ.FatWj_subst')
FIRST46 = ('  all_goals first\n    | exact jRWn (H47 _ (by assumption)) rfl rfl\n'
           '    | exact jRWn (H52 _ (by assumption)) rfl rfl\n')
# the split at b46's last guard (`.ite (.prim .not [cmp])`, srcR_iteB) leaves its THEN arm (block 47) first, its ELSE (52) second
ORDERED46 = ('  · exact jRWn (H47 _ (by assumption)) rfl rfl\n'
             '  · exact jRWn (H52 _ (by assumption)) rfl rfl\n')
# block → (q bound K in `hq : s_q ≤ 2^61 + K`, jump hypotheses (name, target, q at the jump), the closer, the cuts' paths)
BLOCKS = {
    51: (5, [('H52', 52, '(s_q + 1 + 10)')],
         '  all_goals exact jRWn (H52 _ (by assumption)) rfl rfl\n',
         ['E,6', 'E,13', 'E,19', 'E,19,E']),
    46: (0, [('H47', 47, '(s_q + 1 + 4)'), ('H52', 52, '(s_q + 1 + 4)')],
         ORDERED46,
         ['E,4', 'E,15', 'E,22', 'E,28', 'E,28,E', 'E,28,E,2']),
}
DOC = {51: 'Block 51 (for.end145): the OPT record\'s fixed bytes at q + 1 + 0..10 (two gep-chain joins), its movechk probe, then '
           'block 52 at q + 1 + 10',
       46: 'Block 46 (while.end): the root label\'s 0 at q, the question\'s type and class at q + 1 + 0..3 (gep-chain joins), its '
           'movechk probe, the max_udp_size test: block 47 or block 52, each at q + 1 + 4'}
PROBES = [('attempts/SrcWj4CutProbe.lean', 'logs/bf-839.log'), ('attempts/SrcWj4CutProbe2.lean', 'logs/bf-840.log')]
COUNT = '#count_heartbeats in\nset_option maxHeartbeats 3000000 in\n'


def refuse(msg):
    print('mk_cares_whole_s3c2b_cut: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


_split_cache = {}


def split(k, path):
    if (k, path) in _split_cache:
        return _split_cache[(k, path)]
    r = subprocess.run([sys.executable, '-I', os.path.join(TOOLS, 'split_block_path.py'), os.path.join(HERE, TERM), str(k), path],
                       capture_output=True, text=True)
    if r.returncode != 0:
        refuse('split_block_path %d %s: rc %d %s' % (k, path, r.returncode, r.stderr.strip()))
    out = dict(l.split(' ', 1) for l in r.stdout.rstrip('\n').split('\n'))
    pl = out['PATH'].split(' ', 1)
    kinds = [kd for _, kd in re.findall(r'(\d+):(.*?)(?= \d+:|$)', pl[1])] if len(pl) == 2 else []
    n = len(kinds)
    if out['LIVE'] != '%d:state %d:fixatom' % (n, n + 1):
        refuse('block %d at %s: LIVE is %r, not the state and the fix atom' % (k, path, out['LIVE']))
    _split_cache[(k, path)] = (kinds, out['TEXT'])
    return kinds, out['TEXT']


def segs(path):
    return [x for x in path.split(',') if x]


def rounds(k, a, b):
    """any_goals rounds from path a to path b (b extends a): one per spine binding or guard; checks the joins' side goals."""
    ka = split(k, a)[0] if a else []
    kb = split(k, b)[0]
    if kb[:len(ka)] != ka or not ','.join(segs(b)).startswith(','.join(segs(a)[:-1])):
        refuse('block %d: %s does not extend %s' % (k, b, a))
    guards = sum(1 for x in segs(b) if x in 'TE') - sum(1 for x in segs(a) if x in 'TE')
    stretch = kb[len(ka):]
    # a join at stretch binding s closes its side goal 3 rounds later; the stretch ends at its last binding: need s + 3 <= len - 1
    for s, kind in enumerate(stretch):
        if kind == 'letE:join' and s + 3 > len(stretch) - 1:
            refuse('block %d %s→%s: the join at stretch binding %d leaves its side goal open at the cut' % (k, a, b, s))
    return len(stretch) + guards


def thm_text(text, name):
    """A theorem's text from `theorem NAME ` through its last line (the line before the next blank line)."""
    m = re.search(r'^theorem %s .*?(?=\n\n|\Z)' % re.escape(name), text, re.S | re.M)
    return m.group(0).rstrip('\n') if m else None


def stmt(text, name):
    """A theorem's statement: from `theorem NAME ` to the end of the first line that ends with ` := by`."""
    m = re.search(r'^theorem %s .*? := by$' % re.escape(name), text, re.S | re.M)
    return m.group(0) if m else None


def readings():
    """name → (heartbeats, log, probe file) from each probe file and its log, by order; later probes override earlier ones."""
    out = {}
    for pf, lg in PROBES:
        pp, lp = os.path.join(HERE, pf), os.path.join(HERE, lg)
        if not (os.path.exists(pp) and os.path.exists(lp)):
            continue
        ptxt = open(pp, encoding='utf-8').read()
        names = re.findall(r'^#count_heartbeats in\nset_option maxHeartbeats 3000000 in\n/--.*?-/\ntheorem (\w+) ', ptxt,
                           re.S | re.M)
        log = open(lp, encoding='utf-8').read()
        counts = [int(x) for x in re.findall(r'^Used (\d+) heartbeats, which is', log, re.M)]
        if 'saltbuild EXIT=0' not in log or len(counts) != len(names):
            refuse('%s: %d readings for %d pieces, or no EXIT=0' % (lg, len(counts), len(names)))
        for n, c in zip(names, counts):
            out[n] = (c, lg, pf, thm_text(ptxt, n))
    return out


def main(argv):
    rest = argv[1:]
    mode = rest[0] if rest[:1] in (['--probe'], ['--record']) else None
    rest = rest[1:]
    only, name, outdir = None, 'SrcWj4CutProbe', None
    while rest:
        if rest[0] == '--only' and len(rest) > 1:
            only, rest = int(rest[1]), rest[2:]
        elif rest[0] == '--name' and len(rest) > 1:
            name, rest = rest[1], rest[2:]
        elif rest[0] == '--outdir' and len(rest) > 1:
            outdir, rest = rest[1], rest[2:]
        else:
            refuse('usage: --probe [--only K] [--name NAME] [--outdir DIR] | --record --outdir DIR')
    if mode is None:
        refuse('usage: --probe … | --record --outdir DIR')
    probe = mode == '--probe'
    if not probe and (outdir is None or os.path.realpath(outdir) == os.path.realpath(HERE)):
        refuse('--record writes to a DRY directory, never this repo')
    outdir = outdir or HERE
    sk = open(os.path.join(HERE, SKEL), encoding='utf-8').read()
    sd = re.search(r'^def SRW \(R : Finmap \(fun _ : Int => Nat\)\) \(name call bufp buflenp : Int\) \(k : Nat\) (.*) : Prop :=$',
                   sk, re.M)
    if not sd:
        refuse('no SRW def')
    binders = re.findall(r'\((s_\w+) : ([^)]*)\)', sd.group(1))
    names = [b for b, _ in binders]
    B = ' '.join('(%s : %s)' % b for b in binders)
    U = ' '.join(names)
    R = 'R name call bufp buflenp'
    FR = R + ' Ln hf hLn'

    def srw(k, q='s_q'):
        return 'SRW %s %d %s' % (R, k, ' '.join(q if n == 's_q' else n for n in names))

    def sw(k):
        return 'WJ.sW %d %s name bufp buflenp call s_48 s_65' % (k, ' '.join(n for n in names if n not in ('s_48', 's_65')))

    gj = open(os.path.join(HERE, 'Brownfield/GreenCaresWholeJ.lean'), encoding='utf-8').read()
    sm = re.search(r'^def sW \(n : Nat\) (.*) : Atom₂ :=$', gj, re.M)
    if not sm:
        refuse('no sW def')
    swb = re.findall(r'\((\w+) : [^)]*\)', sm.group(1))
    exp = [n for n in names if n not in ('s_48', 's_65')] + ['s_name', 's_bufp', 's_buflenp', 's_call', 's_48', 's_65']
    if swb != exp:
        refuse('sW binders %s, not %s' % (swb, exp))
    body = re.search(r'WJ\.sW k (.*?)\), σ\)', sk)
    if not body or body.group(1).strip() != sw(0).split(' ', 2)[2].strip():
        refuse('SRW passes sW %r, the generator %r' % (body.group(1) if body else None, sw(0).split(' ', 2)[2]))

    reads = {} if probe else readings()
    pref = COUNT if probe else ''

    def gen(k, tails_override=None):
        K, hyps, closer, cuts = BLOCKS[k]
        HY = ' '.join('(%s : %s)' % (h, srw(t, q)) for h, t, q in hyps)
        HA = ' '.join(h for h, _, _ in hyps)
        QB = '(h0 : 0 ≤ s_q) (hq : s_q ≤ %d)' % (B61 + K)
        defs, tails = [], []
        for i, p in enumerate(cuts):
            kinds, text = split(k, p)
            tn = 't%d%s' % (k, 'abcdefgh'[i])
            if tails_override and tn in tails_override:
                text = tails_override[tn](text)
            tails.append((tn, p, kinds))
            defs.append('/-- T\'s block %d at path %s (%d bindings: %s), free indices renumbered (0 the state, 1 the fix atom). '
                        'GENERATED by tools/split_block_path.py %d %s. -/\ndef %s : Code :=\n  %s\n'
                        % (k, p, len(kinds), ' '.join(kinds) if kinds else '-', k, p, tn, text))
        pieces = []

        def doc(nm, what):
            if probe:
                return what
            r = reads.get(nm)
            return what + (' Elaboration %s heartbeats (%s, %s).' % ('{:,}'.format(r[0]), r[1].split('/')[-1][:-4], 'probe')
                           if r else '')

        for i in range(len(cuts) - 1, -1, -1):
            tn, p, _ = tails[i]
            cn = 'c%d%s' % (k, 'abcdefgh'[i])
            if i == len(cuts) - 1:
                walk = '  vrunRSNJG WJ.FatWj_subst\n' + closer
                what = '%s\'s suffix at %s to its jumps, in range on every store with region map R.' % (DOC[k].split(' (')[0], p)
            else:
                nt, np_, _ = tails[i + 1]
                nc = 'c%d%s' % (k, 'abcdefgh'[i + 1])
                n = rounds(k, p, np_)
                walk = ('  (try vnorm WJ.FatWj_subst)\n  iterate %d (try (any_goals (vstepRSNJG; try vnorm WJ.FatWj_subst)))\n'
                        '  have h := %s %s %s %s %s\n  simp only [substSeqW, %s, WJ.sW, %s] at h\n  exact h _ (by assumption)\n'
                        % (n, nc, FR, U, 'h0 hq', HA, nt, VNORM))
                what = ('%s\'s suffix at %s, in range on every store with region map R: %d rounds to %s, then %s.'
                        % (DOC[k].split(' (')[0], p, n, np_, nc))
            pieces.append((cn, '''
%s/-- %s -/
theorem %s %s %s %s :
    ∀ σ : Store, σ.R = R → SrcInRange (substSeqW [%s, WJ.FatWj] (raiseT %s), σ) := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  simp only [substSeqW, %s, WJ.sW]
%s''' % (pref, doc(cn, what), cn, B, QB, HY, sw(k), tn, tn, walk)))
        tn, p, _ = tails[0]
        n = rounds(k, '', p)
        what = ('%s. CUT (ARM B, no budget): its entry and %d rounds to %s, then c%da.' % (DOC[k], n, p, k))
        head = '''
%s/-- %s -/
theorem w%dR %s %s %s :
    %s := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goRW %d rfl rfl rfl ?_; (try vnorm WJ.FatWj_subst)
  iterate %d (try (any_goals (vstepRSNJG; try vnorm WJ.FatWj_subst)))
  have h := c%da %s %s h0 hq %s
  simp only [substSeqW, %s, WJ.sW, %s] at h
  exact h _ (by assumption)
''' % (pref, doc('w%dR' % k, what), k, B, QB, HY, srw(k), k, n, k, FR, U, HA, tn, VNORM)
        pieces.append(('w%dR' % k, head))
        return defs, pieces

    sub = ('\n/-- Close an open term: substitute for index 0, then for the new index 0, … (SrcCvj\'s `substSeq`). -/\n'
           'def substSeqW : List Atom₂ → Tm₂ → Tm₂\n  | [], e => e\n  | v :: vs, e => substSeqW vs (e.subst 0 v)\n\n')
    sec = ('\nsection\nvariable (R : Finmap (fun _ : Int => Nat)) (name call bufp buflenp : Int) (Ln : Nat) '
           '(hf : R.lookup name = some Ln)\n    (hLn : Ln ≤ 2 ^ 60)\ninclude hf hLn\n')
    opens = 'open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN'
    blocks = [only] if only else [51, 46]

    def write(rel, text):
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text)
        print('%s: %d lines, %d theorems, %d tails' % (rel, text.count('\n'), len(re.findall(r'^theorem ', text, re.M)),
                                                       len(re.findall(r'^def t\d+[a-h] ', text, re.M))))

    if probe:
        defs, pieces = [], []
        for k in blocks:
            d, ps = gen(k)
            defs += d
            pieces += [t for _, t in ps]
        hdr = ('/-\n  STATUS-vir row 801 stage S3c-2b ARM B CUT PROBE (GENERATED by tools/mk_cares_whole_s3c2b_cut.py --probe; NOT of record):\n'
               '  block(s) %s cut at the paths in the generator; each piece under #count_heartbeats (elaboration only).\n-/\n'
               % ' and '.join(str(b) for b in blocks))
        text = (hdr + 'import Brownfield.S2B.SrcWj3\nimport Mathlib.Util.CountHeartbeats\n\nnamespace Brownfield.SRCWJ.CP\n'
                + opens + ' Brownfield.SRCWJ\n\nset_option Elab.async false\nset_option debug.skipKernelTC true\n' + sub
                + '\n'.join(defs) + sec + ''.join(pieces) + '\nend\n\nend Brownfield.SRCWJ.CP\n')
        write('attempts/%s.lean' % name, text)
    else:
        old = subprocess.run(['git', '-C', HERE, 'show', '%s:%s' % (ARMA, ARMA_PATH)], capture_output=True, text=True)
        if old.returncode != 0:
            refuse('git show %s:%s' % (ARMA, ARMA_PATH))
        old = old.stdout
        m = re.search(r'\n(/-- \*\*The back, b46–b55, in range.*?)\n\nend\n', old, re.S)
        if not m:
            refuse('no w46F in ARM A')
        w46F = m.group(1) + '\n'
        defs, pieces = [], []
        for k in (51, 46):
            d, ps = gen(k)
            defs += d
            pieces += ps
        missing = [n for n, _ in pieces if n not in reads]
        if missing:
            refuse('pieces with no probe reading: %s' % missing)
        stale = [n for n, t in pieces if reads[n][3] != thm_text(t, n)]
        if stale:
            refuse('pieces whose text differs from their probe\'s: %s' % stale)
        over = [(n, reads[n][0]) for n, _ in pieces if reads[n][0] >= 200000]
        if over:
            refuse('pieces over the default budget at their probe: %s' % over)
        hdr = ('/-\n  STATUS-vir row 801 stage S3c-2b, ARM B (PREDICTIONS-CARES-WHOLE-X86-S3C2B-ARMB; GENERATED by\n'
               '  tools/mk_cares_whole_s3c2b_cut.py --record, do not edit): blocks 46 and 51 of the whole at stage 3, each CUT into\n'
               '  declarations that fit the default heartbeat budget; no `set_option`. ARM A\'s two disclosed budgets (a8f8ad0) are gone and\n'
               '  no statement changed: w51R, w46R and w46F read as at a8f8ad0. Each cut follows T\'s guard and gep-chain join branches\n'
               '  (tools/split_block_path.py); a piece states its suffix in range and the one before it bridges by `exact`. The fork:\n'
               '  the bus @129,805,276.\n-/\n')
        allnames = [n for n, _ in pieces] + ['w46F']
        green = (hdr + 'import Brownfield.S2B.SrcWj3\n\nnamespace Brownfield.SRCWJ\n' + opens + '\n' + sub + '\n'.join(defs)
                 + sec + ''.join(t for _, t in pieces) + '\n' + w46F + '\nend\n\nend Brownfield.SRCWJ\n\n'
                 + ''.join('#print axioms Brownfield.SRCWJ.%s\n' % a for a in allnames))
        for nm in ('w51R', 'w46R', 'w46F'):
            a, b = stmt(old, nm), stmt(green, nm)
            if not a or a != b:
                refuse('the statement of %s differs from ARM A\'s' % nm)
        print('statements of w51R, w46R, w46F byte-identical to %s' % ARMA)
        if re.search(r'^\s*set_option', green, re.M):
            refuse('a set_option line in the record')
        # the red: block 51's chain whole, t51c's guard at q + 1 + 11 (its FIRST `(.const (.int 10))`, which must be in the guard)

        def mut(text):
            g = text.index('(.const (.int 10))')
            if not text.startswith('(.ite (.prim .eq [(.prim .add [(.prim .add [') or text.find('(.ret') < g or text.find('(.letE') < g:
                refuse('t51c\'s first 10 is not in its guard')
            return text[:g] + '(.const (.int 11))' + text[g + len('(.const (.int 10))'):]
        rd, rp = gen(51, {'t51c': mut})
        red = ('/-\n  STATUS-vir row 801 stage S3c-2b ARM B (PREDICTIONS-CARES-WHOLE-X86-S3C2B-ARMB): the red, GENERATED by\n'
               '  tools/mk_cares_whole_s3c2b_cut.py --record: the record\'s block-51 chain whole, ONE change: t51c\'s guard reads\n'
               '  q + 1 + 11 where T\'s reads q + 1 + 10. c51b\'s bridge must refuse that tail.\n-/\n'
               'import Brownfield.S2B.SrcWj3\n\nnamespace Brownfield.SRCWJ.CR\n' + opens + ' Brownfield.SRCWJ\n' + sub
               + '\n'.join(rd) + sec + ''.join(t for _, t in rp) + '\nend\n\nend Brownfield.SRCWJ.CR\n')
        write('Brownfield/S2B/SrcWj4.lean', green)
        write('attempts/SrcWj4CutRed.lean', red)
        rl = red.split('\n')
        c51b = [j for j, l in enumerate(rl) if l.startswith('theorem c51b ')]
        ex = [j + 1 for j, l in enumerate(rl) if l == '  exact h _ (by assumption)' and c51b and j > c51b[0]]
        print('red: the mutated guard on line(s) %s; c51b\'s bridge `exact` on line %s'
              % ([j + 1 for j, l in enumerate(rl) if '(.const (.int 11))' in l], ex[:1]))
        for nm, _ in pieces:
            print('reading %-5s %9s  %s' % (nm, '{:,}'.format(reads[nm][0]), reads[nm][1]))
    if probe:
        for k in blocks:
            prev = ''
            for c in BLOCKS[k][3]:
                print('block %d: %s → %s in %d rounds' % (k, prev or 'entry', c, rounds(k, prev, c)))
                prev = c
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
