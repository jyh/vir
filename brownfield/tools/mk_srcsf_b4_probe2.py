#!/usr/bin/env python3
"""mk_srcsf_b4_probe2.py — STATUS-vir row 596 stage 3: the SECOND measurement of block 4's kernel cost, never a fix.

bf-316: c2..c16 (block 4 after 2..16 automatic steps, the rest sorry) pass the kernel at the default 200k; c17 (+ the manual addNsw,
`exact addNswByte`) and cfull time out. Two readings: (P) the addNsw step is pathological in the kernel (the goal's zext operand
`setWidth (asBits-cast …)` against addNswByte's `b.setWidth 32`), or (C) the cost is cumulative and step 17 tips it.
This writes attempts/SrcSfB4Probe2.lean (SrcSf lines up to block 6's lemma, then):
  - b16x100k: c16 at maxHeartbeats 100000 (does the 16-step prefix fit in half the budget?);
  - b17x400k, b17x2M, b17x20M: c17 at 400k, 2M and 20M (a bracket of step 17's cost; MEASUREMENT ONLY, a probe is not of record);
  - e17: 15 automatic steps, then zext and addNsw by hand in greenF's form (zextByte: the zext as `ofInt 32 b.toNat`; then
    TLOps' addNsw32 on two `ofInt 32` operands), at the DEFAULT limit. If e17 passes where c17 failed, (P) holds and its form is
    the cure.
usage: python3 -I tools/mk_srcsf_b4_probe2.py      (the output must not exist; opened 'x')
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcSf.lean')
OUT = os.path.join(ROOT, 'attempts', 'SrcSfB4Probe2.lean')
STEP = '  (vstepRS; try vnorm FatF_subst)\n'
SIG = '(n0 m s i : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ 3825) : SRF R p pb 4 n0 m s i := by\n  intro σ hσ\n  refine goF 4 rfl rfl rfl ?_\n'
C17 = '''  vrunRS FatF_subst
  rename_i n1 σ' hσ' n2
  refine srcR_mop (c := .bits .w32 (BitVec.ofInt 32 (s + ((BitVec.ofInt 8 n2).toNat : Int)))) rfl ?_ (inRL_of_noPrim rfl) ?_
  · simp only [constsOf_two, Option.bind_some]
    exact addNswByte (BitVec.ofInt 8 n2) hs0 hs1
  all_goals sorry
'''
ZEXT = '''/-- `zext i8 → i32` of ANY byte, in TLOps' `ofInt 32` form (greenF's zext8_32 for a symbolic byte). -/
theorem zextByte (b : BitVec 8) :
    (MOp.zext .p8_32).apply [.bits .w8 b] = some (.bits .w32 (BitVec.ofInt 32 (b.toNat : Int))) := by
  show some (Const.bits .w32 (b.setWidth 32)) = _
  rw [setWidth8_32]
'''
E17 = '''  vnorm FatF_subst
''' + STEP * 15 + '''  rename_i n1 σ' hσ' n2
  refine srcR_mop (c := .bits .w32 (BitVec.ofInt 32 ((BitVec.ofInt 8 n2).toNat : Int))) rfl ?_ (inRL_of_noPrim rfl) ?_
  · simp only [constsOf_one, Option.bind_some]
    exact zextByte (BitVec.ofInt 8 n2)
  vnorm FatF_subst
  refine srcR_mop (vs := [b32 s, .const (.bits .w32 (BitVec.ofInt 32 ((BitVec.ofInt 8 n2).toNat : Int)))])
    (c := .bits .w32 (BitVec.ofInt 32 (s + ((BitVec.ofInt 8 n2).toNat : Int)))) rfl ?_ (inRL_of_noPrim rfl) ?_
  · have hb : (BitVec.ofInt 8 n2).toNat < 256 := (BitVec.ofInt 8 n2).isLt
    rw [b32, constsOf_two, Option.bind_some]
    exact addNsw32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  all_goals sorry
'''


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    cut = next(i for i, l in enumerate(lines) if l.startswith('/-- Block 6'))
    sec = next(i for i, l in enumerate(lines) if l.startswith('section'))
    body = ['/- A MEASUREMENT (tools/mk_srcsf_b4_probe2.py): block 4 kernel cost, bracketed. Not of record. -/']
    body += lines[:sec] + [ZEXT] + lines[sec:cut]
    body.append('set_option maxHeartbeats 100000 in\ntheorem b16x100k ' + SIG + '  vnorm FatF_subst\n' + STEP * 16 + '  all_goals sorry\n')
    for tag, hb in (('400k', 400000), ('2M', 2000000), ('20M', 20000000)):
        body.append('set_option maxHeartbeats %d in\ntheorem b17x%s ' % (hb, tag) + SIG + C17)
    body.append('theorem e17 ' + SIG + E17)
    body += ['end', '', 'end Brownfield.SRCF', '']
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(body))
    print('%s: SrcSf lines 1..%d copied, zextByte before the section; b16x100k, b17x400k/2M/20M, e17' % (
        os.path.relpath(OUT, ROOT), cut))
    return 0


if __name__ == '__main__':
    sys.exit(main())
