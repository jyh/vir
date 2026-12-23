#!/usr/bin/env python3
"""mk_cares_whole_s3c1.py — STATUS-vir row 801 stage S3c-1 (PREDICTIONS-CARES-WHOLE-X86-S3C1): classes A and B of
PLAN-CARES-WHOLE-X86-S3, the whole of c-ares's FRONT in range at stage 3 (`SrcInRange`): blocks 0–3 and 6–14 (4 and 5 are the
skeleton's), assembled in CPS up to block 15, whose in-range fact is a hypothesis (S3b's w15R supplies it; S3d composes).

usage: python3 -I tools/mk_cares_whole_s3c1.py [--outdir DIR] [--probe]
       writes DIR/Brownfield/S2B/SrcWj2.lean (default DIR this tree; opened 'x'); with --probe, DIR/attempts/SrcWj2Probe.lean
       instead: the same text with `#count_heartbeats in` before every docstring, `Elab.async false` and `debug.skipKernelTC`
       (a MEASUREMENT, attempts/ only; card count-heartbeats-async), and no `#print axioms`.

READ, never typed: SRW's 20 scalar binders (S2B/SrcWj0.lean) and every jump's slot changes, which this tool CHECKS against T's
term through tools/block_map_summary.py's reading of the whole (logs/block-map-cares-whole-j.summary.out): a block whose printed
jumps differ from the ones a lemma here assumes is REFUSED.
THE FORMS (probe bf-807, attempts/SrcWj2FormProbe.lean): after b1's load of name[0 + toInt len] the splitting stepper leaves
`0 ≤ 0 + len.toInt` and `0 + len.toInt < ↑Ln`; b3's jump carries `Bin.add.ap len 1#Width.w64.n`; the DECIDING stepper (StepJS
`vrunRSJ`) decides b7's `w6 <u 12` from a `toNat` fact in context, the splitting one leaves both arms.
THE LOOPS: strlen (b1–b3) at name.addr = 0 by strong induction on Ln − len.toNat, its bound from the load (as SrcFj's loops);
the header memset (b7–b9) at q = 0 by induction on 12 − w6.toNat, its test decided by `vrunRSJ` in each case (crc32's SrcCv form).
Every other block is stepped by the splitting stepper (`vrunRSNJ`, the skeleton's family) and every jump goes through S3b's `jRWn`.
"""
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
SKEL = 'Brownfield/S2B/SrcWj0.lean'
MAP = 'logs/block-map-cares-whole-j.summary.out'


def refuse(msg):
    print('mk_cares_whole_s3c1: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def jumps_of(summary):
    """{block: [(target, {slot: value})]} from block_map_summary's text."""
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
            sets.pop('25', None)            # the tuple's terminator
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
    if len(names) != 20:
        refuse('SRW has %d scalar binders' % len(names))
    pos = {n: i + 1 for i, n in enumerate(names)}      # x.i is SRW's i-th scalar binder (x.19-x.22 are the caps)
    # the jumps this file assumes, checked against T's term
    J = jumps_of(open(os.path.join(HERE, MAP), encoding='utf-8').read())

    def x(n):
        return str(pos[n])
    expect = {
        0: [(1, {x('s_retval'): '(32,', x('s_dnsclass_addr'): 'x.1', x('s_type_addr'): 'x.2', x('s_id_addr'): 'x.3',
                 x('s_rd_addr'): 'x.4', x('s_max_udp_size_addr'): 'x.5', x('s_len'): '(64,', x('s_buflen'): '(64,',
                 x('s_w6'): '(64,', x('s_w6137'): '(64,', x('s_q'): '(0,)', x('s_name_addr'): '(0,)', x('s_p'): '(0,)'})],
        1: [(2, {}), (4, {})], 2: [(3, {})], 3: [(1, {x('s_len'): 'inc'})],
        6: [(7, {x('s_w6'): '(64,', x('s_q'): '(0,)'})], 7: [(8, {}), (10, {})], 8: [(9, {})],
        9: [(7, {x('s_w6'): 'inc11'})], 10: [(11, {}), (12, {})], 11: [(13, {})], 12: [(13, {})], 13: [(14, {}), (15, {})],
        14: [(15, {})]}
    for k, js in expect.items():
        got = [(t, {s: v for s, v in d.items()}) for t, d in J.get(k, [])]
        if [t for t, _ in got] != [t for t, _ in js] or any(set(g) != set(e) for (_, g), (_, e) in zip(got, js)):
            refuse('block %d: T\'s jumps %s, this file assumes %s' % (k, got, js))
    # the values at b0's jump, checked for the constant ones: (32, 0) and (64, 0) are zero words
    for s in ('s_retval', 's_len', 's_buflen', 's_w6', 's_w6137'):
        if J[0][0][1][x(s)] not in ('(32,', '(64,'):
            refuse('b0 sets %s to %s' % (s, J[0][0][1][x(s)]))
    print('jumps of blocks %s match T\'s term (%s)' % (sorted(expect), MAP))

    def args(sub=None):
        sub = sub or {}
        return ' '.join(sub.get(n, n) for n in names)

    def bdecl(skip=()):
        return ' '.join('(%s : %s)' % b for b in binders if b[0] not in skip)

    def cargs(sub, skip):
        """The explicit slot arguments of a lemma declared with bdecl(skip): skipped binders are NOT passed."""
        return ' '.join(sub.get(n, n) for n in names if n not in skip)
    R = 'R name call bufp buflenp'
    FR = R + ' Ln hf hLn'
    us = ' '.join(['_'] * 20)

    def srw(k, sub=None):
        return 'SRW %s %d %s' % (R, k, args(sub))
    Q0 = {'s_q': '0'}
    out = []

    def block(nm, k, doc, skip, hyps, concl_sub, body, stepper='vrunRSNJ'):
        out.append('''
/-- %s -/
theorem %s %s%s :
    %s := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goRW %d rfl rfl rfl ?_; %s WJ.FatWj_subst
%s''' % (doc, nm, bdecl(skip), (' ' + hyps) if hyps else '', srw(k, concl_sub), k, stepper, body))

    def jump(H, extra=''):
        return '  all_goals exact jRWn (%s _ (by assumption)) rfl rfl%s\n' % (H, extra)
    # ---- class B (q = 0): 14, 13, 12, 11, 10, 9, 8, the memset loop at 7, 6
    block('w14R', 14, 'Block 14 (if.then38): ARCOUNT\'s two bytes at q + 10 (two gep-chain joins), then block 15.', ['s_q'],
          '(H15 : %s)' % srw(15, Q0), Q0, jump('H15'), stepper='vrunRSNJG')
    block('w13R', 13, 'Block 13 (if.end33): QDCOUNT\'s two bytes at q + 4, then a test (max_udp_size): block 14 or block 15.',
          ['s_q'], '(H14 : %s) (H15 : %s)' % (srw(14, Q0), srw(15, Q0)), Q0,
          '  all_goals first\n    | exact jRWn (H14 _ (by assumption)) rfl rfl\n    | exact jRWn (H15 _ (by assumption)) rfl rfl\n', stepper='vrunRSNJG')
    for k, lab in ((11, 'if.then24'), (12, 'if.else')):
        block('w%dR' % k, k, 'Block %d (%s): the flags byte at q + 2 read back and rewritten, then block 13.' % (k, lab), ['s_q'],
              '(H13 : %s)' % srw(13, Q0), Q0, jump('H13'))
    block('w10R', 10, 'Block 10 (for.end12): the id at q + 0, 1 and the flags byte at q + 2, then a test (rd): block 11 or 12.',
          ['s_q'], '(H11 : %s) (H12 : %s)' % (srw(11, Q0), srw(12, Q0)), Q0,
          '  all_goals first\n    | exact jRWn (H11 _ (by assumption)) rfl rfl\n    | exact jRWn (H12 _ (by assumption)) rfl rfl\n')
    block('w9R', 9, 'Block 9 (for.inc10): w6 := w6 + 1, then block 7.', ['s_q'],
          '(H7 : %s)' % srw(7, {'s_q': '0', 's_w6': '(s_w6 + 1#64)'}), Q0, jump('H7'))
    block('w8R', 8, 'Block 8 (for.body8): a zero stored at q + toInt w6 (q = 0, so the offset is `0 + toInt`, in range by type), '
          'then block 9.', ['s_q'], '(H9 : %s)' % srw(9, Q0), Q0, jump('H9'))
    # the memset loop at block 7, by induction on 12 − w6.toNat, its test decided in each case
    W = {'s_q': '0', 's_w6': 'w'}
    skipW = ['s_q', 's_w6']
    out.append('''
/-- `toNat` of a 64-bit counter plus one, below 2^63 (the two loops' step). -/
theorem toNat_inc64 (x : BitVec 64) (h : x.toNat < 9223372036854775808) : (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  have h1 : (1#64).toNat = 1 := rfl
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- A load's bound on a `0 + toInt` index, as a `toNat` bound (strlen's measure). -/
theorem toNat_lt_of_idx (x : BitVec 64) (L : Nat) (h0 : (0 : Int) ≤ 0 + x.toInt) (h1 : (0 : Int) + x.toInt < L) :
    x.toNat < L := by
  have h := BitVec.toInt_eq_toNat_cond x
  split at h <;> omega

/-- The header memset at block 7 (w6 <u 12, q = 0), by induction on 12 − w6.toNat; each case's test DECIDED by StepJS's
  `vrunRSJ` from the case's fact (crc32's form). Its exit, block 10 at w6 ≥ 12, is H10. -/
theorem w7L %(B)s
    (H10 : ∀ w : BitVec 64, 12 ≤ w.toNat → %(S10)s) :
    ∀ (k : Nat) (w : BitVec 64), k = 12 - w.toNat → %(S7)s := by
  intro k
  induction k with
  | zero =>
    intro w hk σ hσ
    have hw : 12 ≤ w.toNat := by omega
    refine goRW 7 rfl rfl rfl ?_; vrunRSJ WJ.FatWj_subst
    all_goals exact jRWn (H10 w hw _ (by assumption)) rfl rfl
  | succ k ih =>
    intro w hk σ hσ
    have hw : w.toNat < 12 := by omega
    have H9 : %(S9)s :=
      w9R %(FR)s %(U9)s (ih (w + 1#64) (by rw [toNat_inc64 w (by omega)]; omega))
    refine goRW 7 rfl rfl rfl ?_; vrunRSJ WJ.FatWj_subst
    all_goals exact jRWn (w8R %(FR)s %(U8)s H9 _ (by assumption)) rfl rfl
''' % dict(B=bdecl(skipW), S10=srw(10, W), S7=srw(7, W), S9=srw(9, W), FR=FR,
           U9=cargs({'s_w6': 'w'}, ['s_q']),
           U8=cargs({'s_w6': 'w'}, ['s_q'])))
    block('w6R', 6, 'Block 6 (if.end): w6 := 0, q := 0, then the memset (block 7).', [],
          '(H7 : %s)' % srw(7, {'s_q': '0', 's_w6': '0#64'}), None, jump('H7'))
    # ---- class A: 3, 2, the strlen loop at 1, 0
    block('w3R', 3, 'Block 3 (for.inc): len := len + 1, then block 1.', [],
          '(H1 : %s)' % srw(1, {'s_len': '(s_len + 1#64)'}), None, jump('H1'))
    block('w2R', 2, 'Block 2 (for.body): block 3.', [], '(H3 : %s)' % srw(3), None, jump('H3'))
    NL = {'s_name_addr': '0', 's_len': 'l'}
    out.append('''
/-- The strlen loop at block 1 (name.addr = 0), by strong induction on Ln − len.toNat: each pass loads name[0 + toInt len], so
  0 ≤ toInt len < Ln (the load's bound, SrcFj's form), and returns through blocks 2 and 3 at len + 1. Its exit, block 4, is H4 at
  every len. -/
theorem w1L %(B)s
    (H4 : ∀ l : BitVec 64, %(S4)s) :
    ∀ (k : Nat) (l : BitVec 64), k = Ln - l.toNat → %(S1)s := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hk σ hσ
    have h60 : Ln ≤ 1152921504606846976 := hLn
    have H2 : l.toNat < Ln → %(S2)s := fun hl =>
      w2R %(FR)s %(U)s (w3R %(FR)s %(U)s (ih _ (by rw [toNat_inc64 l (by omega)]; omega) (l + 1#64) rfl))
    refine goRW 1 rfl rfl rfl ?_; vrunRSNJ WJ.FatWj_subst
    all_goals first
      | exact jRWn (H4 l _ (by assumption)) rfl rfl
      | exact jRWn (H2 (toNat_lt_of_idx l Ln (by assumption) (by assumption)) _ (by assumption)) rfl rfl
''' % dict(B=bdecl(['s_name_addr', 's_len']), S4=srw(4, NL), S1=srw(1, NL), S2=srw(2, NL), FR=FR,
           U=args(NL)))
    # block 0 → 1 at T's initial state; the whole front assembled in CPS, block 15 a hypothesis over every len and w6
    init = {'s_retval': '0#32', 's_dnsclass_addr': 's_dnsclass', 's_type_addr': 's_type', 's_id_addr': 's_id',
            's_rd_addr': 's_rd', 's_max_udp_size_addr': 's_max_udp_size', 's_len': '0#64', 's_buflen': '0#64', 's_w6': '0#64',
            's_w6137': '0#64', 's_q': '0', 's_name_addr': '0', 's_p': '0'}
    block('w0R', 0, 'Block 0 (entry): *bufp and *buflenp zeroed at offset 0 of their caps, then block 1 at T\'s initial state.',
          [], '(H1 : %s)' % srw(1, init), None, jump('H1'))
    at15 = dict(init, s_len='l', s_w6='w')
    out.append('''
/-- **The front, b0–b14, in CPS (row 801 S3c-1).** Block 0 is in range on every store with region map R, from any state, given
  block 15 in range at the state the front leaves: T's initial values, len after the size computation (any l) and w6 after the
  header memset (any w). The strlen loop, the size computation and its ENOMEM arm (the skeleton's w4R, w5R), the header memset and
  the header's id, flags, QDCOUNT and ARCOUNT bytes. -/
theorem w0F %(B)s
    (H15 : ∀ l w : BitVec 64, %(S15)s) :
    %(S0)s := by
  have h60 : Ln ≤ 1152921504606846976 := hLn
  have H6 : ∀ l : BitVec 64, %(S6)s := fun l =>
    w6R %(FR)s %(U6)s
      (w7L %(FR)s %(U7)s
        (fun w _ => w10R %(FR)s %(U10)s
          (w11R %(FR)s %(U10)s (w13R %(FR)s %(U10)s (w14R %(FR)s %(U10)s (H15 l w)) (H15 l w)))
          (w12R %(FR)s %(U10)s (w13R %(FR)s %(U10)s (w14R %(FR)s %(U10)s (H15 l w)) (H15 l w))))
        _ 0#64 rfl)
  exact w0R %(FR)s %(U0)s
    (w1L %(FR)s %(U1)s (fun l => w4R R name call bufp buflenp %(U4)s H6) _ 0#64 rfl)
''' % dict(B=bdecl(), S15=srw(15, at15), S0=srw(0), S6=srw(6, dict(init, s_len='l')), FR=FR,
           U6=args(dict(init, s_len='l')),
           U7=cargs(dict(init, s_len='l'), ['s_q', 's_w6']),
           U10=cargs(dict(init, s_len='l', s_w6='w'), ['s_q']), U0=args(),
           U1=cargs(init, ['s_name_addr', 's_len']),
           U4=args(dict(init, s_len='l'))))
    hdr = ('/-\n  STATUS-vir row 801 stage S3c-1 (PREDICTIONS-CARES-WHOLE-X86-S3C1; GENERATED by tools/mk_cares_whole_s3c1.py, do not\n'
           '  edit): classes A and B of PLAN-CARES-WHOLE-X86-S3, the whole of c-ares ares_create_query\'s FRONT in range at stage 3:\n'
           '  blocks 0-3 and 6-14 (4 and 5 are the skeleton\'s), assembled in CPS up to block 15 (`w0F`). Each jump\'s slot changes\n'
           '  were checked against T\'s term by the generator. The strlen loop takes its bound from its load (SrcFj\'s form); the\n'
           '  header memset decides its test by StepJS\'s deciding stepper in each case of an induction on 12 - w6 (SrcCv\'s form).\n-/\n')
    imports = 'import Brownfield.S2B.SrcWj1\nimport Brownfield.S2B.StepJS\nimport Brownfield.S2B.SrcGc\n'
    pre = '''
namespace Brownfield.SRCWJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN
'''
    sec = '''
section
variable (R : Finmap (fun _ : Int => Nat)) (name call bufp buflenp : Int) (Ln : Nat) (hf : R.lookup name = some Ln)
    (hLn : Ln ≤ 2 ^ 60)
include hf hLn
'''
    body = ''.join(out)
    # the two helper lemmas sit outside the section (they take no section variable)
    helpers = re.search(r'\n/-- `toNat` of a 64-bit counter.*?split at h <;> omega\n', body, re.S)
    if not helpers:
        refuse('helpers not found')
    body = body.replace(helpers.group(0), '')
    axioms = ['toNat_inc64', 'toNat_lt_of_idx', 'w14R', 'w13R', 'w10R', 'w8R', 'w7L', 'w6R', 'w3R', 'w1L', 'w0R', 'w0F']
    tail = '\nend\n\nend Brownfield.SRCWJ\n'
    if probe:
        imports += 'import Mathlib.Util.CountHeartbeats\n'
        pre += '\nset_option Elab.async false\nset_option debug.skipKernelTC true\n'
        hb = helpers.group(0)
        hb = re.sub(r'^/--', '#count_heartbeats in\n/--', hb, flags=re.M)
        body = re.sub(r'^/--', '#count_heartbeats in\n/--', body, flags=re.M)
        text = hdr + imports + pre + hb + sec + body + tail
        rel = 'attempts/SrcWj2Probe.lean'
    else:
        text = (hdr + imports + pre + helpers.group(0) + sec + body + tail
                + ''.join('\n#print axioms Brownfield.SRCWJ.%s' % a for a in axioms) + '\n')
        rel = 'Brownfield/S2B/SrcWj2.lean'
    files = [(rel, text)]
    if not probe:
        # the RED: w9R's text whole, ONE change: the memset's successor named at w6 + 2 where block 9 sets w6 + 1 (a single-arm
        # jump, so one goal and one error, at the `exact` line's last `rfl`)
        m9 = re.search(r'\n(/-- Block 9 \(for\.inc10\).*?\n)(?=\n/--)', body, re.S)
        if not m9 or m9.group(1).count('(s_w6 + 1#64)') != 1:
            refuse('the red\'s anchor is not unique in w9R')
        red9 = m9.group(1).replace('(s_w6 + 1#64)', '(s_w6 + 2#64)').replace('theorem w9R ', 'theorem w9R_2 ')
        red = ('/-\n  STATUS-vir row 801 stage S3c-1 (PREDICTIONS-CARES-WHOLE-X86-S3C1): the RED, GENERATED by tools/mk_cares_whole_s3c1.py:\n'
               '  w9R\'s text whole, ONE change: the header memset\'s successor named at w6 + 2, where block 9 sets w6 + 1.\n'
               '  Expected: ONE error, at the last `rfl` of the `exact` line.\n-/\n'
               'import Brownfield.S2B.SrcWj2\n\nnamespace Brownfield.SRCWJ.RT2\n'
               'open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRCWJ\n'
               + sec + '\n' + red9 + '\nend\n\nend Brownfield.SRCWJ.RT2\n')
        files.append(('attempts/SrcWj2Red.lean', red))
    for rel_, text_ in files:
        p = os.path.join(outdir, rel_)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text_)
        extra = ''
        if rel_.endswith('Red.lean'):
            ls = text_.split('\n')
            ex = [j for j, l in enumerate(ls) if 'exact jRWn (H7 ' in l]
            if len(ex) != 1:
                refuse('the red\'s exact line is not unique')
            extra = '; the red exact at line %d, its last rfl at column %d' % (ex[0] + 1, ls[ex[0]].rfind('rfl'))
        print('%s: %d lines, %d theorems%s' % (rel_, text_.count('\n'), len(re.findall(r'^theorem ', text_, re.M)), extra))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
