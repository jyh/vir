#!/usr/bin/env python3
"""mk_cares_whole_s3c2b.py — STATUS-vir row 801 stage S3c-2b, ARM A (PREDICTIONS-CARES-WHOLE-X86-S3C2B; the fork posted on the bus
@129,805,276): blocks 46 and 51 of the whole at stage 3, each under a DISCLOSED per-declaration heartbeat budget at its measured
need (bf-816, elaboration only, walked by SrcGc's `vrunRSNJG`: w46R 802,316, w51R 608,599), and `w46F`, block 46 in range at
every state with 0 ≤ q ≤ 2^61: S3b's H46, assembled with S3c-2a's w47F and w52R. Arm B (cuts) is queued; it changes no statement.

usage: python3 -I tools/mk_cares_whole_s3c2b.py [--outdir DIR]   (writes DIR/Brownfield/S2B/SrcWj4.lean and two reds,
       DIR/attempts/SrcWj4RedBudget.lean and DIR/attempts/SrcWj4Red.lean, each opened 'x')

READ, never typed: SRW's binders (S2B/SrcWj0.lean). The jumps of b46 (8 sites, to 47 or 52, q + 1 + 4) and b51 (4 sites, to 52,
q + 1 + 10) were checked against T's term by tools/mk_cares_whole_s3c2.py (S3c-2a), and are checked again here.
Each budget line is `set_option maxHeartbeats N in` BEFORE the docstring (card docstring-after-set-option); N is the reading
rounded up with a margin: 1,000,000 (25 % over 802,316) and 800,000 (31 % over 608,599).
bf-816's assembly slip is fixed: block 52's hypothesis quantifies w6137 as well as q and buflen (the OPT path changes w6137).
The reds: (budget) w51R's text whole WITHOUT its budget line, at the default 200,000: it must time out, which shows the budget is
load-bearing; (semantic) `w46F`'s text whole, ONE change: block 52 on the direct path named at q + 1 + 5 where block 46 jumps at q + 1 + 4.
"""
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
SKEL = 'Brownfield/S2B/SrcWj0.lean'
MAP = 'logs/block-map-cares-whole-j.summary.out'
B61 = 2305843009213693952
BUDGET = {'w46R': 1000000, 'w51R': 800000}
MEASURED = {'w46R': 802316, 'w51R': 608599}


def refuse(msg):
    print('mk_cares_whole_s3c2b: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def main(argv):
    outdir = HERE
    if argv[1:2] == ['--outdir'] and len(argv) == 3:
        outdir = argv[2]
    elif len(argv) > 1:
        refuse('usage: [--outdir DIR]')
    sk = open(os.path.join(HERE, SKEL), encoding='utf-8').read()
    sd = re.search(r'^def SRW \(R : Finmap \(fun _ : Int => Nat\)\) \(name call bufp buflenp : Int\) \(k : Nat\) (.*) : Prop :=$',
                   sk, re.M)
    if not sd:
        refuse('no SRW def')
    binders = re.findall(r'\((s_\w+) : ([^)]*)\)', sd.group(1))
    names = [b for b, _ in binders]
    q = str(names.index('s_q') + 1)
    summ = open(os.path.join(HERE, MAP), encoding='utf-8').read()

    def jumps(k):
        out, cur = [], None
        for line in summ.split('\n'):
            m = re.match(r'^block (\d+) ', line)
            if m:
                cur = int(m.group(1))
            m = re.match(r'^\s+-> (\d+)(.*)$', line)
            if m and cur == k:
                out.append((int(m.group(1)), re.findall(r'x\.(\d+):=(.*?)(?= x\.\d+:=|$)', m.group(2).strip())))
        return out
    for k, ts, K in ((46, [47, 52] * 4, 4), (51, [52] * 4, 10)):
        js = jumps(k)
        if [t for t, _ in js] != ts:
            refuse('block %d jumps to %s' % (k, [t for t, _ in js]))
        for _, sets in js:
            d = dict(sets)
            d.pop('25', None)
            if list(d) != [q] or not d[q].startswith('add[add[x.%s,' % q) or ('(%d,)]' % K) not in d[q]:
                refuse('block %d: a jump sets %s, not q := q + 1 + %d' % (k, d, K))
    print('jumps of blocks 46 and 51 match T\'s term (q + 1 + 4 and q + 1 + 10)')

    def args(sub=None, skip=()):
        sub = sub or {}
        return ' '.join(sub.get(n, n) for n in names if n not in skip)
    B = ' '.join('(%s : %s)' % b for b in binders)
    R = 'R name call bufp buflenp'
    FR = R + ' Ln hf hLn'

    def srw(k, sub=None):
        return 'SRW %s %d %s' % (R, k, args(sub))

    def qb(K):
        return '(h0 : 0 ≤ s_q) (hq : s_q ≤ %d)' % (B61 + K)

    def lemma(nm, k, K, doc, hyps, body, budget=True):
        bl = ('set_option maxHeartbeats %d in\n' % BUDGET[nm]) if budget else ''
        return '''
%s/-- %s -/
theorem %s %s %s %s :
    %s := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goRW %d rfl rfl rfl ?_; vrunRSNJG WJ.FatWj_subst
%s''' % (bl, doc, nm, B, qb(K), hyps, srw(k), k, body)
    d51 = ('Block 51 (for.end145): the OPT record\'s fixed bytes at q + 1 + 0..10 (two gep-chain joins), its movechk probe, then '
           'block 52 at q + 1 + 10. BUDGET %d, disclosed: measured %d (bf-816, elaboration only).' % (BUDGET['w51R'],
                                                                                                      MEASURED['w51R']))
    h51 = '(H52 : %s)' % srw(52, {'s_q': '(s_q + 1 + 10)'})
    j51 = '  all_goals exact jRWn (H52 _ (by assumption)) rfl rfl\n'
    w51 = lemma('w51R', 51, 5, d51, h51, j51)
    d46 = ('Block 46 (while.end): the root label\'s 0 at q, the question\'s type and class at q + 1 + 0..3 (gep-chain joins), its '
           'movechk probe, the max_udp_size test: block 47 or block 52, each at q + 1 + 4. BUDGET %d, disclosed: measured %d '
           '(bf-816, elaboration only).' % (BUDGET['w46R'], MEASURED['w46R']))
    h46 = '(H47 : %s) (H52 : %s)' % (srw(47, {'s_q': '(s_q + 1 + 4)'}), srw(52, {'s_q': '(s_q + 1 + 4)'}))
    j46 = ('  all_goals first\n    | exact jRWn (H47 _ (by assumption)) rfl rfl\n'
           '    | exact jRWn (H52 _ (by assumption)) rfl rfl\n')
    w46 = lemma('w46R', 46, 0, d46, h46, j46)
    Q5 = {'s_q': '(s_q + 1 + 4)'}
    A52 = {'s_q': 'qq', 's_buflen': 'bf', 's_w6137': 'wz'}

    def w46F(nm, q52):
        return '''
/-- **The back, b46–b55, in range (row 801 S3c-2)**: block 46 is in range on every store with region map R (name's region of
  length Ln ≤ 2^60), at every state with 0 ≤ q ≤ 2^61: S3b's H46. Block 46, then the OPT path (S3c-2a's w47F: the memset, then
  block 51) or straight to block 52 (S3c-2a's w52R), then the skeleton's 53, 54, 55. -/
theorem %(nm)s %(B)s %(QB)s :
    %(S46)s := by
  have H52 : ∀ (qq : Int) (bf wz : BitVec 64), 0 ≤ qq → qq ≤ %(Q16)d →
      SRW R name call bufp buflenp 52 %(A52)s := fun qq bf wz h1 h2 =>
    w52R %(FR)s %(A52)s h1 h2
  have H51 : ∀ w : BitVec 64, 11 ≤ w.toNat → %(S51)s := fun w _ =>
    w51R %(FR)s %(U51)s (by omega) (by omega) (H52 _ _ _ (by omega) (by omega))
  exact w46R %(FR)s %(U)s h0 hq
    (w47F %(FR)s %(U47)s (by omega) (by omega) H51)
    (H52 %(Q52)s _ _ (by omega) (by omega))
''' % dict(nm=nm, B=B, QB=qb(0), S46=srw(46), Q16=B61 + 16, A52=args(A52), FR=FR,
           S51=srw(51, dict(Q5, s_w6137='w')), U51=args(dict(Q5, s_w6137='w')), U=args(), U47=args(Q5), Q52=q52)
    hdr = ('/-\n  STATUS-vir row 801 stage S3c-2b, ARM A (PREDICTIONS-CARES-WHOLE-X86-S3C2B; GENERATED by tools/mk_cares_whole_s3c2b.py,\n'
           '  do not edit): blocks 46 and 51 of the whole at stage 3, each under a DISCLOSED per-declaration heartbeat budget at its\n'
           '  measured need (bf-816: 802,316 and 608,599, elaboration only), and `w46F`, block 46 in S3b\'s H46 form. Arm B (cuts,\n'
           '  queued) removes the budgets without changing a statement. The fork: the bus @129,805,276.\n-/\n')
    imp = 'import Brownfield.S2B.SrcWj3\n'
    pre = '\nnamespace Brownfield.SRCWJ\nopen VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN\n'
    sec = ('\nsection\nvariable (R : Finmap (fun _ : Int => Nat)) (name call bufp buflenp : Int) (Ln : Nat) '
           '(hf : R.lookup name = some Ln)\n    (hLn : Ln ≤ 2 ^ 60)\ninclude hf hLn\n')
    tail = '\nend\n\nend Brownfield.SRCWJ\n'
    green = (hdr + imp + pre + sec + w51 + w46 + w46F('w46F', '_') + tail
             + ''.join('\n#print axioms Brownfield.SRCWJ.%s' % a for a in ('w51R', 'w46R', 'w46F')) + '\n')
    if green.count('set_option maxHeartbeats') != 2:
        refuse('the budget lines are not exactly two')
    w51nb = lemma('w51R', 51, 5, d51, h51, j51, budget=False).replace('theorem w51R ', 'theorem w51R_nb ')
    redB = ('/-\n  STATUS-vir row 801 stage S3c-2b (PREDICTIONS-CARES-WHOLE-X86-S3C2B): the BUDGET red, GENERATED by\n'
            '  tools/mk_cares_whole_s3c2b.py: w51R\'s text whole WITHOUT its budget line, at the default 200,000. It must time out.\n-/\n'
            + imp + '\nnamespace Brownfield.SRCWJ.RB\n'
            'open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRCWJ\n' + sec + w51nb
            + '\nend\n\nend Brownfield.SRCWJ.RB\n')
    redS = ('/-\n  STATUS-vir row 801 stage S3c-2b (PREDICTIONS-CARES-WHOLE-X86-S3C2B): the SEMANTIC red, GENERATED by\n'
            '  tools/mk_cares_whole_s3c2b.py: w46F\'s text whole, ONE change: block 52 on the direct path named at q + 1 + 5, where block 46 jumps at\n'
            '  q + 1 + 4.\n-/\n'
            'import Brownfield.S2B.SrcWj4\n\nnamespace Brownfield.SRCWJ.RS\n'
            'open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRCWJ\n' + sec
            + w46F('w46F_5', '(s_q + 1 + 5)') + '\nend\n\nend Brownfield.SRCWJ.RS\n')
    for rel, text in (('Brownfield/S2B/SrcWj4.lean', green), ('attempts/SrcWj4RedBudget.lean', redB),
                      ('attempts/SrcWj4Red.lean', redS)):
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text)
        extra = ''
        if rel == 'attempts/SrcWj4Red.lean':
            ls = text.split('\n')
            ex = [j + 1 for j, l in enumerate(ls) if '(s_q + 1 + 5)' in l]
            extra = '; the mutated H52 argument on line(s) %s' % ex
        print('%s: %d lines, %d theorems%s' % (rel, text.count('\n'), len(re.findall(r'^theorem ', text, re.M)), extra))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
