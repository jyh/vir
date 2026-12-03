#!/usr/bin/env python3
"""mk_srcsf_b4_probe.py — STATUS-vir row 596 stage 3: a MEASUREMENT of bf-314's red, never a fix (bf-309's form).

bf-314: SrcSf's y4R (block 4) ELABORATED, and its KERNEL check hit a deterministic timeout at the default limit (:84:8). This writes
attempts/SrcSfB4Probe.lean: SrcSf.lean's text up to block 6's lemma (header, defs, helpers, the section's variables), then block 4
cut after k in-block steps, each cut its OWN theorem at the default limit, the rest closed by `sorry`. Not of record.
  - c{k}: goF 4, then k steps of (vstepRS; try vnorm), then `all_goals sorry`;
  - c17: all 16 automatic steps and the manual addNsw (y4R's text), the jump by sorry;
  - cfull: y4R's whole proof (bf-314's timeout, the positive control).
The first cut whose kernel check times out bounds the costly prefix. A cut at the store (k = 10) is the candidate cure.
usage: python3 -I tools/mk_srcsf_b4_probe.py      (the output must not exist; opened 'x')
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcSf.lean')
OUT = os.path.join(ROOT, 'attempts', 'SrcSfB4Probe.lean')
CUTS = [2, 4, 8, 10, 13, 16]
HEAD = ('theorem c{k} (n0 m s i : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ 3825) : SRF R p pb 4 n0 m s i := by\n'
        '  intro σ hσ\n  refine goF 4 rfl rfl rfl ?_\n  vnorm FatF_subst\n')
STEP = '  (vstepRS; try vnorm FatF_subst)\n'
C17 = '''theorem c17 (n0 m s i : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ 3825) : SRF R p pb 4 n0 m s i := by
  intro σ hσ
  refine goF 4 rfl rfl rfl ?_
  vrunRS FatF_subst
  rename_i n1 σ' hσ' n2
  refine srcR_mop (c := .bits .w32 (BitVec.ofInt 32 (s + ((BitVec.ofInt 8 n2).toNat : Int)))) rfl ?_ (inRL_of_noPrim rfl) ?_
  · simp only [constsOf_two, Option.bind_some]
    exact addNswByte (BitVec.ofInt 8 n2) hs0 hs1
  all_goals sorry
'''


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    cut = next(i for i, l in enumerate(lines) if l.startswith('/-- Block 6'))
    y4 = next(i for i, l in enumerate(lines) if l.startswith('theorem y4R '))
    y4end = next(i for i in range(y4 + 1, len(lines)) if lines[i].startswith('/--') or lines[i].startswith('theorem '))
    body = ['/- A MEASUREMENT (tools/mk_srcsf_b4_probe.py): block 4 cut after k steps. Not of record. -/'] + lines[:cut]
    for k in CUTS:
        body.append(HEAD.format(k=k) + STEP * k + '  all_goals sorry\n')
    body.append(C17)
    full = '\n'.join(lines[y4:y4end]).replace('theorem y4R ', 'theorem cfull ', 1)
    body.append(full)
    body += ['end', '', 'end Brownfield.SRCF', '']
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(body))
    print('%s: SrcSf lines 1..%d copied; cuts %s, c17, cfull (y4R lines %d..%d)' % (
        os.path.relpath(OUT, ROOT), cut, CUTS, y4 + 1, y4end))
    return 0


if __name__ == '__main__':
    sys.exit(main())
