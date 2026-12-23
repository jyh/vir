#!/usr/bin/env python3
"""mk_cares_whole_s3c2.py — STATUS-vir row 801 stage S3c-2 (PREDICTIONS-CARES-WHOLE-X86-S3C2): class D of PLAN-CARES-WHOLE-X86-S3,
the whole of c-ares's BACK in range at stage 3 (`SrcInRange`): blocks 46–52 (53, 54, 55 are the skeleton's), assembled as `w46F`:
block 46 in range at every state with 0 ≤ q ≤ 2^61 — the form of S3b's H46.

usage: python3 -I tools/mk_cares_whole_s3c2.py [--outdir DIR] [--probe]
       writes DIR/Brownfield/S2B/SrcWj3.lean (opened 'x'); with --probe, DIR/attempts/SrcWj3Probe.lean instead (every declaration
       under `#count_heartbeats in`, `Elab.async false`, `debug.skipKernelTC`; a MEASUREMENT, attempts/ only).

READ, never typed: SRW's binders (S2B/SrcWj0.lean); every block's jumps (target and changed slots) are CHECKED against T's term
through logs/block-map-cares-whole-j.summary.out and the tool refuses on a difference.
q's bound per block: 46 at q ≤ 2^61 (H46's form), 47–51 at q ≤ 2^61 + 5 (b46 adds 1 + 4), 52 at q ≤ 2^61 + 16 (b51 adds 1 + 10).
THE OPT MEMSET (b48–b50, w6137 <u 11) by induction on 11 − w6137.toNat, its test DECIDED by StepJS's `vrunRSJ` (S3c-1's w7L form);
b49 stores at q + toInt w6137 with q free, so it states the counter's bound as an Int beside it (`toInt_lt11`).
b46 and b51 hold gep-chain joins: `vrunRSNJG` (S2B/SrcGc.lean). b52 holds two selects: `vrunRSNJS` (S2B/SrcSel.lean).
"""
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
SKEL = 'Brownfield/S2B/SrcWj0.lean'
MAP = 'logs/block-map-cares-whole-j.summary.out'
B61 = 2305843009213693952


def refuse(msg):
    print('mk_cares_whole_s3c2: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def jumps_of(summary):
    out, cur = {}, None
    for line in summary.split('\n'):
        m = re.match(r'^block (\d+) ', line)
        if m:
            cur = int(m.group(1))
            out[cur] = []
            continue
        m = re.match(r'^\s+-> (\d+)(.*)$', line)
        if m and cur is not None:
            sets = dict(re.findall(r'x\.(\d+):=(\S+)', m.group(2)))
            sets.pop('25', None)
            out[cur].append((int(m.group(1)), sets))
    return out


def main(argv):
    outdir, probe = HERE, '--probe' in argv
    a = [x for x in argv[1:] if x != '--probe']
    if a[:1] == ['--outdir'] and len(a) == 2:
        outdir = a[1]
    elif a:
        refuse('usage: [--outdir DIR] [--probe]')
    sk = open(os.path.join(HERE, SKEL), encoding='utf-8').read()
    sd = re.search(r'^def SRW \(R : Finmap \(fun _ : Int => Nat\)\) \(name call bufp buflenp : Int\) \(k : Nat\) (.*) : Prop :=$',
                   sk, re.M)
    if not sd:
        refuse('no SRW def')
    binders = re.findall(r'\((s_\w+) : ([^)]*)\)', sd.group(1))
    names = [b for b, _ in binders]
    pos = {n: str(i + 1) for i, n in enumerate(names)}
    J = jumps_of(open(os.path.join(HERE, MAP), encoding='utf-8').read())
    q, w, bl = pos['s_q'], pos['s_w6137'], pos['s_buflen']
    expect = {46: [47, 52] * 4, 47: [48], 48: [49, 51], 49: [50], 50: [48], 51: [52] * 4, 52: [53, 54]}
    sets = {46: {q}, 47: {w}, 48: set(), 49: set(), 50: {w}, 51: {q}, 52: {bl}}
    for k, ts in expect.items():
        got = J.get(k, [])
        if [t for t, _ in got] != ts or any(set(d) != sets[k] for _, d in got):
            refuse('block %d: T\'s jumps %s, this file assumes targets %s changing %s' % (k, got, ts, sets[k]))
    print('jumps of blocks %s match T\'s term (%s)' % (sorted(expect), MAP))

    def args(sub=None, skip=()):
        sub = sub or {}
        return ' '.join(sub.get(n, n) for n in names if n not in skip)

    def bdecl(skip=()):
        return ' '.join('(%s : %s)' % b for b in binders if b[0] not in skip)
    R = 'R name call bufp buflenp'
    FR = R + ' Ln hf hLn'

    def srw(k, sub=None):
        return 'SRW %s %d %s' % (R, k, args(sub))

    def qb(K):
        return '(h0 : 0 ≤ s_q) (hq : s_q ≤ %d)' % (B61 + K)

    def hq(K):
        return '  have hq\' : s_q ≤ %d := hq\n' % (B61 + K)
    out = []

    def block(nm, k, doc, hyps, body, stepper='vrunRSNJ', K=None, skip=()):
        out.append('''
/-- %s -/
theorem %s %s %s :
    %s := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
%s  refine goRW %d rfl rfl rfl ?_; %s WJ.FatWj_subst
%s''' % (doc, nm, bdecl(skip), hyps, srw(k, {n: n for n in names}), hq(K) if K is not None else '', k, stepper, body))

    def jumps1(H):
        return '  all_goals exact jRWn (%s _ (by assumption)) rfl rfl\n' % H

    def jumps2(Ha, Hb):
        return ('  all_goals first\n    | exact jRWn (%s _ (by assumption)) rfl rfl\n    | exact jRWn (%s _ (by assumption)) rfl rfl\n'
                % (Ha, Hb))
    # b52: buflen := q − base, two selects, a test: 53 or 54 (the skeleton's, general)
    U = args()
    block('w52R', 52, 'Block 52 (if.end159): buflen := q − buf (`sub.ptr.sub`), its two selects, the 255-byte test: block 53 or '
          '54.', qb(16),
          '  all_goals first\n    | exact jRWn (w53R R name call bufp buflenp %s _ (by assumption)) rfl rfl\n'
          '    | exact jRWn (w54R R name call bufp buflenp %s _ (by assumption)) rfl rfl\n'
          % (' '.join(['_'] * 20), ' '.join(['_'] * 20)), stepper='vrunRSNJS', K=16)
    # ADDENDUM (probe bf-816): b51 (608,599) and b46 (802,316) are 3-4x the 200,000 budget uncut; they are S3c-2b's (cuts)
    block('w50R', 50, 'Block 50 (for.inc143): w6137 := w6137 + 1, then block 48.',
          '(H48 : %s)' % srw(48, {'s_w6137': '(s_w6137 + 1#64)'}), jumps1('H48'))
    out.append('''
/-- A counter under 11 is its own `toInt` (the OPT memset's offset `q + toInt w6137`, with q free). -/
theorem toInt_lt11 (x : BitVec 64) (h : x.toNat < 11) : BitVec.toInt (n := Width.w64.n) x = (x.toNat : Int) :=
  BitVec.toInt_eq_toNat_of_lt (by show 2 * x.toNat < 18446744073709551616; omega)
''')
    block('w49R', 49, 'Block 49 (for.body141): a zero stored at q + toInt w6137 (the counter under 11), then block 50.',
          '(hw : s_w6137.toNat < 11) ' + qb(5) + ' (H50 : %s)' % srw(50),
          jumps1('H50'), K=5)
    # the w6137 lemma body needs its Int bound in context before the stepper
    out[-1] = out[-1].replace('  refine goRW 49', '  have hwi := toInt_lt11 s_w6137 hw\n  refine goRW 49')
    block('w47R', 47, 'Block 47 (if.then136): w6137 := 0, then block 48.', '(H48 : %s)' % srw(48, {'s_w6137': '0#64'}),
          jumps1('H48'))
    W = {'s_w6137': 'w'}
    out.append('''
/-- The OPT memset at block 48 (w6137 <u 11), by induction on 11 − w6137.toNat; each case's test DECIDED by StepJS's `vrunRSJ`.
  Its exit, block 51 at w6137 ≥ 11, is H51. -/
theorem w48L %(B)s %(QB)s
    (H51 : ∀ w : BitVec 64, 11 ≤ w.toNat → %(S51)s) :
    ∀ (k : Nat) (w : BitVec 64), k = 11 - w.toNat → %(S48)s := by
  intro k
  induction k with
  | zero =>
    intro w hk σ hσ
    have hw : 11 ≤ w.toNat := by omega
    refine goRW 48 rfl rfl rfl ?_; vrunRSJ WJ.FatWj_subst
    all_goals exact jRWn (H51 w hw _ (by assumption)) rfl rfl
  | succ k ih =>
    intro w hk σ hσ
    have hw : w.toNat < 11 := by omega
    have H50 : %(S50)s :=
      w50R %(FR)s %(UW)s (ih (w + 1#64) (by rw [toNat_inc64 w (by omega)]; omega))
    refine goRW 48 rfl rfl rfl ?_; vrunRSJ WJ.FatWj_subst
    all_goals exact jRWn (w49R %(FR)s %(UW)s hw h0 hq H50 _ (by assumption)) rfl rfl
''' % dict(B=bdecl(['s_w6137']), QB=qb(5), S51=srw(51, W), S48=srw(48, W), S50=srw(50, W), FR=FR, UW=args(W)))
    out.append('''
/-- **The OPT path of the back (row 801 S3c-2a)**: block 47 is in range on every store with region map R, at every state with
  0 ≤ q ≤ 2^61 + 5, given block 51 in range where the OPT memset leaves it (w6137 ≥ 11). Block 51 itself, and block 46 that
  reaches 47 and 52, are S3c-2b's (each over the budget uncut, bf-816). -/
theorem w47F %(B)s %(QB)s
    (H51 : ∀ w : BitVec 64, 11 ≤ w.toNat → %(S51)s) :
    %(S47)s :=
  w47R %(FR)s %(U)s (w48L %(FR)s %(U48)s h0 hq H51 _ 0#64 rfl)
''' % dict(B=bdecl(), QB=qb(5), S51=srw(51, W), S47=srw(47), FR=FR, U=args(), U48=args(skip=('s_w6137',))))
    hdr = ('/-\n  STATUS-vir row 801 stage S3c-2a (PREDICTIONS-CARES-WHOLE-X86-S3C2A; GENERATED by tools/mk_cares_whole_s3c2.py, do not\n'
           '  edit): class D of PLAN-CARES-WHOLE-X86-S3 WITHOUT its two flagged blocks: the OPT memset (b47-b50) assembled as `w47F`\n'
           '  with block 51 a hypothesis, and b52 (the length and its two selects, SrcSel\'s `vrunRSNJS`). b46 and b51 (gep-chain joins,\n'
           '  802,316 and 608,599 heartbeats uncut, probe bf-816) are S3c-2b\'s cuts. Each block\'s jumps were checked against T\'s term\n'
           '  by the generator. The OPT memset decides its test per case (S3c-1\'s form); b49 states the counter\'s Int bound.\n-/\n')
    imports = 'import Brownfield.S2B.SrcWj2\n'
    pre = '\nnamespace Brownfield.SRCWJ\nopen VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN\n'
    sec = ('\nsection\nvariable (R : Finmap (fun _ : Int => Nat)) (name call bufp buflenp : Int) (Ln : Nat) '
           '(hf : R.lookup name = some Ln)\n    (hLn : Ln ≤ 2 ^ 60)\ninclude hf hLn\n')
    body = ''.join(out)
    helper = re.search(r'\n/-- A counter under 11.*?omega\)\n', body, re.S)
    if not helper:
        refuse('helper not found')
    body = body.replace(helper.group(0), '')
    axioms = ['toInt_lt11', 'w52R', 'w50R', 'w49R', 'w47R', 'w48L', 'w47F']
    tail = '\nend\n\nend Brownfield.SRCWJ\n'
    if probe:
        imports += 'import Mathlib.Util.CountHeartbeats\n'
        pre += '\nset_option Elab.async false\nset_option debug.skipKernelTC true\n'
        text = (hdr + imports + pre + re.sub(r'^/--', '#count_heartbeats in\n/--', helper.group(0), flags=re.M) + sec
                + re.sub(r'^/--', '#count_heartbeats in\n/--', body, flags=re.M) + tail)
        rel = 'attempts/SrcWj3Probe.lean'
    else:
        text = (hdr + imports + pre + helper.group(0) + sec + body + tail
                + ''.join('\n#print axioms Brownfield.SRCWJ.%s' % a for a in axioms) + '\n')
        rel = 'Brownfield/S2B/SrcWj3.lean'
    files = [(rel, text)]
    if not probe:
        # the RED: w47R's text whole, ONE change: the OPT memset's successor named at w6137 = 1 where block 47 sets 0 (a single-arm
        # jump: one goal, one error, at the `exact` line's last `rfl`)
        m47 = re.search(r'\n(/-- Block 47 \(if\.then136\).*?\n)(?=\n/--)', body, re.S)
        if not m47 or m47.group(1).count(' 0#64 ') != 1:
            refuse('the red\'s anchor is not unique in w47R')
        red47 = m47.group(1).replace(' 0#64 ', ' 1#64 ').replace('theorem w47R ', 'theorem w47R_1 ')
        red = ('/-\n  STATUS-vir row 801 stage S3c-2a (PREDICTIONS-CARES-WHOLE-X86-S3C2A): the RED, GENERATED by\n'
               '  tools/mk_cares_whole_s3c2.py: w47R\'s text whole, ONE change: the OPT memset\'s successor named at w6137 = 1, where\n'
               '  block 47 sets 0. Expected: ONE error, at the last `rfl` of the `exact` line.\n-/\n'
               'import Brownfield.S2B.SrcWj3\n\nnamespace Brownfield.SRCWJ.RT3\n'
               'open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRCWJ\n'
               + sec + '\n' + red47 + '\nend\n\nend Brownfield.SRCWJ.RT3\n')
        files.append(('attempts/SrcWj3Red.lean', red))
    for rel_, text_ in files:
        p = os.path.join(outdir, rel_)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text_)
        extra = ''
        if rel_.endswith('Red.lean'):
            ls = text_.split('\n')
            ex = [j for j, l in enumerate(ls) if 'exact jRWn (H48 ' in l]
            if len(ex) != 1:
                refuse('the red\'s exact line is not unique')
            extra = '; the red exact at line %d, its last rfl at column %d' % (ex[0] + 1, ls[ex[0]].rfind('rfl'))
        print('%s: %d lines, %d theorems%s' % (rel_, text_.count('\n'), len(re.findall(r'^theorem ', text_, re.M)), extra))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
