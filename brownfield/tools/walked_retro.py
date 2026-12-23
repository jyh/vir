#!/usr/bin/env python3
"""walked_retro.py — STATUS-vir row 790: the WALKED retro-check. Each HARDENED program already proved through stage 3 is priced
per block by tools/weighted_planner.py (both readings, PINNED and WALKED), and each block is read against HOW its Src*j.lean
proved it. A calibration read, NOT a scored prediction: neither reading was pinned before these files were built.

usage: python3 -I tools/walked_retro.py [--all]     (any cwd; --all prints every block, not only those worth a read)
       python3 -I tools/walked_retro.py --selftest  (R1-R4; each goes red on its mutant)

No Lean is run. The Src file is read as TEXT, by these rules, which are the whole of its judgement:
- A DECLARATION is a `theorem` or `lemma` line; its text runs to the next declaration. Its BUDGET is the N of a
  `set_option maxHeartbeats N in` above it (no other declaration between), else the file's `set_option maxHeartbeats N`, else 200000.
- A declaration WALKS iff its text runs a stepper (a token starting `vrun` or `vstep`). Its name's FIRST digits are its block TAG
  (k1B → 1, z24p3 → 24, s2R0 → 2). The stepper's own lemmas (srcR_*, inR_*, goR, goRR, jR) and the program theorem
  (*_srcInRange) are not block walks. Any other
  walking declaration with no digits in its name is refused, never guessed. The name's
  suffix is NOT read: in SrcKj `k1B` walks block 1 and `k1R` only assembles its loop.
- A block's PROOF is its walking declarations: ONE (it fit, at that budget), SEVERAL (a CUT), or NONE (walked inside another
  block's declaration: a TRIP, or never reached alone).
Per block and reading: COST ≥ θ = 200000 is FLAGGED. AGREE when (flagged) = (cut, or one declaration at a RAISED budget); OVER when
flagged but proved in one declaration at 200000; OVER-RAISED when COST ≥ the raised budget yet one declaration; UNDER when not
flagged but cut or raised. A block with NONE is reported, never scored (its cost is spent in a trip the per-block model cannot see).
LIMITS: each hardened Src file was DERIVED from its plain one by renames (its cuts and raised budgets may be inherited, not needed);
a declaration's walk may cover more than its tag's block (a trip); the weights are bf-346's; the kernel is unseen.
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')
THETA = 200000
# (cut_planner.EXTRA key, its stage-3 file): each Src*j.lean's subject TL file, found by its import chain
SUBJECTS = [('adler_cvj', 'SrcAvj'), ('crc32_cvj', 'SrcCvj'), ('strlcpy_mcvj', 'SrcSvj'), ('sum_copy_fcvj', 'SrcSfj'),
            ('unesc_m2_mcvj', 'SrcMj'), ('unesc_packed_fixed_mcvj', 'SrcUj'), ('unesc_packed_mcvj', 'SrcUpj'),
            ('unesc_packed_b1_mcvj', 'SrcBj'), ('cares_count_mcvj', 'SrcKj'), ('cares_count_a1_mcvj', 'SrcKA1j'),
            ('cares_encode_mcvj', 'SrcEj'), ('cares_encode_fixed_mcvj', 'SrcFj'), ('cares_size_fixed_mcvj', 'SrcZj')]


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


WP = load('weighted_planner')
CP = WP.CP
DECL = re.compile(r'^(?:private )?(?:theorem|lemma) (\w+)')
STEP = re.compile(r'\b(?:vrun|vstep)\w*')


def decls(text):
    """[(name, budget, walks)] in file order."""
    out, default, pending, cur = [], 200000, None, None
    for ln in text.split('\n'):
        m = re.match(r'^set_option maxHeartbeats (\d+) in\b', ln)
        if m:
            pending = int(m.group(1))
            if cur:
                out.append(cur)
                cur = None
            continue
        m = re.match(r'^set_option maxHeartbeats (\d+)\s*$', ln)
        if m:
            default = int(m.group(1))
            continue
        m = DECL.match(ln)
        if m:
            if cur:
                out.append(cur)
            cur = [m.group(1), pending if pending is not None else default, ln]
            pending = None
            continue
        if cur:
            cur[2] += '\n' + ln
    if cur:
        out.append(cur)
    return [(n, b, bool(STEP.search(t))) for n, b, t in out]


def tag_of(name):
    m = re.search(r'\d+', name)
    if not m:
        raise CP.Refuse('a walking declaration with no block tag in its name: %s' % name)
    return int(m.group(0))


# the stepper's own lemmas, local copies included (SrcAvj's srcR_mopA), and the program theorem `<prog>_srcInRange`, which
# assembles the blocks (its own walk, if any, is the entry's: the per-block model prices the entry inside every block)
HELPER = re.compile(r'^(?:srcR_\w+|inR_\w+|goRR?|jR|\w+_srcInRange)$')


def proofs(src):
    by = {}
    for n, b, w in decls(open(os.path.join(S2B, src + '.lean'), encoding='utf-8').read()):
        if w and not HELPER.match(n):
            by.setdefault(tag_of(n), []).append((n, b))
    return by


def verdict(cost, prf):
    if not prf:
        return 'NONE'
    flagged, cut, top = cost >= THETA, len(prf) > 1, max(b for _, b in prf)
    if flagged:
        if cut:
            return 'AGREE'
        if top > THETA:
            return 'AGREE' if cost < top else 'OVER-RAISED'
        return 'OVER'
    return 'UNDER' if cut or top > THETA else 'AGREE'


def read(key, src):
    rows = WP.price_rows(key)[0]
    by = proofs(src)
    tags = {r[0] for r in rows}
    for t in by:
        if t not in tags:
            raise CP.Refuse('%s: a walking declaration names block %d, which the term does not have' % (src, t))
    return [(r[0], r[1], r[2], r[3], r[4], by.get(r[0], []), verdict(r[2], by.get(r[0], [])), verdict(r[3], by.get(r[0], [])))
            for r in rows]


def main(argv):
    if '--selftest' in argv:
        return selftest()
    show_all = '--all' in argv
    tot = {'PINNED': {}, 'WALKED': {}}
    for key, src in SUBJECTS:
        rows = read(key, src)
        cut = sum(1 for r in rows if len(r[5]) > 1)
        raised = sum(1 for r in rows if any(b > THETA for _, b in r[5]))
        print('== %s (Src %s): %d blocks; cut %d; raised budget %d; no own walk %d; joined letE %d' % (
            key, src, len(rows), cut, raised, sum(1 for r in rows if not r[5]), sum(r[4] for r in rows)))
        for tag, lab, pc, wc, nj, prf, vp, vw in rows:
            for rd, v in (('PINNED', vp), ('WALKED', vw)):
                tot[rd][v] = tot[rd].get(v, 0) + 1
            if show_all or vp != 'AGREE' or vw != 'AGREE' or pc >= THETA or wc >= THETA:
                print('  b%-2d %-20s PINNED %8.0f %-11s WALKED %8.0f %-11s joined %d  proof %s' % (
                    tag, lab, pc, vp, wc, vw, nj, ', '.join('%s@%d' % p for p in prf) if prf else 'NONE'))
    print('\n== SUMMARY over %d programs (blocks per verdict; NONE is reported, not scored)' % len(SUBJECTS))
    for rd in ('PINNED', 'WALKED'):
        print('  %s  %s' % (rd, '  '.join('%s %d' % kv for kv in sorted(tot[rd].items()))))
    print('LIMIT inherited: each Src*j file was DERIVED from its plain one by renames; a cut or a raised budget may be inherited.')
    print('LIMIT trip: a declaration may walk past its tag\'s block; a block with NONE is spent in some other declaration.')
    print('LIMIT model: bf-346\'s weights (vstepRSN, plain m2); the hardened files step with the J steppers; the kernel is unseen.')
    return 0


# ---------------------------------------------------------------- selftest: each arm must go red on its mutant
def selftest():
    fails = []

    def arm(label, fn):
        try:
            ok = fn()
        except Exception as e:
            fails.append('%s raised %s: %s' % (label, type(e).__name__, str(e)[:120]))
            return
        if not ok:
            fails.append(label)
    kj = {n: (b, w) for n, b, w in decls(open(os.path.join(S2B, 'SrcKj.lean'), encoding='utf-8').read())}
    # R1 the walk is read from the TEXT: SrcKj's k1B walks block 1, its k1R only assembles the loop, and goR walks nothing
    arm('R1 k1B/k1R/goR classified by name, not by text', lambda: kj['k1B'][1] and not kj['k1R'][1] and not kj['goR'][1])
    # R2 the budget, two axes: declarations at 400000 by the parser = `maxHeartbeats 400000 in` lines in SrcAvj's text
    av = open(os.path.join(S2B, 'SrcAvj.lean'), encoding='utf-8').read()
    arm('R2 the raised-budget count differs from the text',
        lambda: sum(1 for _, b, _ in decls(av) if b == 400000) == av.count('set_option maxHeartbeats 400000 in') > 0)
    # R3 the record's known cuts are found: crc32 b4 (s4, s4b) and adler b18, b24 (RESULTS-CUT-PLANNER's positives)
    def r3():
        c, a = proofs('SrcCvj'), proofs('SrcAvj')
        return len(c.get(4, [])) >= 2 and len(a.get(18, [])) >= 2 and len(a.get(24, [])) >= 2 and len(c.get(3, [])) == 1
    arm('R3 a known cut was not found, or a single block read as cut', r3)
    # R4 a walking declaration naming a block the term lacks is refused
    def r4():
        try:
            tag_of('nodigits')
            return False
        except CP.Refuse:
            pass
        return verdict(250000, [('x', 200000)]) == 'OVER' and verdict(250000, [('x', 400000)]) == 'AGREE' \
            and verdict(150000, [('x', 200000), ('y', 200000)]) == 'UNDER' and verdict(150000, []) == 'NONE'
    arm('R4 the tag refusal or a verdict rule moved', r4)
    print('SELFTEST %s: %d arm(s) failed%s' % ('PASS' if not fails else 'FAIL', len(fails), ''.join('\n  ' + f for f in fails)))
    return 0 if not fails else 1


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except CP.Refuse as e:
        print('REFUSED: %s' % e)
        sys.exit(5)
