#!/usr/bin/env python3
"""mk_srcmv_y9_probe.py — STATUS-vir row 600 stage 3: a MEASUREMENT of bf-328's red, never a fix (row 596's bf-316 form).

bf-328: SrcMv's y9R (the default block, mvRet) is red at ONE site, :56:4, the `t ≠ 0` arm's `vrunRSN FatMv_subst`: a `simp` hit
a whnf heartbeat timeout at the default limit. The `t = 0` arm and the nine other block lemmas are green. This writes
attempts/SrcMvY9Probe.lean: SrcMv.lean's text up to y9R's docstring (header, defs, helpers, the section's variables), then the
`t ≠ 0` arm (ht0 a hypothesis) cut after k in-block steps, each cut its OWN theorem at the default limit, the rest closed by
`sorry`. Not of record.
  - c{k}, k = 1..10: goRR, unfold mvRet, vnorm, then k steps of `any_goals (vstepRSN; try vnorm FatMv_subst)` (vrunRSN's own
    step), then `all_goals sorry`. By block_map the arm has 10 in-block steps: ite, letE, load (probe), letE, store, ite,
    letE, load (probe), letE, store; the ret is outside the walk.
  - cfull: the arm's whole text from y9R (the positive control: bf-328's timeout);
  - cz: the `t = 0` arm's whole text (the negative control: green in bf-328).
The first cut that errors names the step. usage: python3 -I tools/mk_srcmv_y9_probe.py   (the output must not exist; opened 'x')
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcMv.lean')
OUT = os.path.join(ROOT, 'attempts', 'SrcMvY9Probe.lean')
CUTS = list(range(1, 11))
SIG = '(t o : Int) (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 60)'
HEAD = ('theorem c{k} ' + SIG + ' (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by\n'
        '  intro σ hσ\n  refine goRR rfl rfl ?_; unfold mvRet\n  (try vnorm FatMv_subst)\n')
STEP = '  any_goals (vstepRSN; try vnorm FatMv_subst)\n'
RET = '    all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatMv_subst])\n'


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    cut = next(i for i, l in enumerate(lines) if l.startswith('/-- Block 9 (the default'))
    y9 = next(i for i, l in enumerate(lines) if l.startswith('theorem y9R '))
    # y9R's text, read from the file so the controls are the file's own arms (fails loudly if the shape moved)
    want = ['  intro σ hσ', '  refine goRR rfl rfl ?_; unfold mvRet', '  by_cases ht0 : t = 0',
            '  · subst ht0; vrunRSN FatMv_subst', RET.rstrip('\n'), '  · vrunRSN FatMv_subst', RET.rstrip('\n')]
    got = lines[y9 + 1:y9 + 1 + len(want)]
    if got != want:
        print('mk_srcmv_y9_probe: REFUSED, y9R body is not the shape this probe was written for', file=sys.stderr)
        for a, b in zip(want, got):
            if a != b:
                print('  want: %r\n  got:  %r' % (a, b), file=sys.stderr)
        return 2
    body = ['/- A MEASUREMENT (tools/mk_srcmv_y9_probe.py): y9R\'s t ≠ 0 arm cut after k steps. Not of record. -/'] + lines[:cut]
    for k in CUTS:
        body.append(HEAD.format(k=k) + STEP * k + '  all_goals sorry\n')
    body.append('theorem cfull ' + SIG + ' (ht0 : ¬t = 0) : SRMv R ua fr 9 sz sa t o := by\n'
                '  intro σ hσ\n  refine goRR rfl rfl ?_; unfold mvRet\n  vrunRSN FatMv_subst\n' + RET.replace('    ', '  ', 1))
    body.append('theorem cz ' + SIG + ' : SRMv R ua fr 9 sz sa 0 o := by\n'
                '  intro σ hσ\n  refine goRR rfl rfl ?_; unfold mvRet\n  vrunRSN FatMv_subst\n' + RET.replace('    ', '  ', 1))
    body += ['end', '', 'end Brownfield.SRCM', '']
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(body))
    print('%s: SrcMv lines 1..%d copied; cuts %s, cfull, cz' % (os.path.relpath(OUT, ROOT), cut, CUTS))
    return 0


if __name__ == '__main__':
    sys.exit(main())
