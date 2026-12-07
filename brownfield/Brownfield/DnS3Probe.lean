/-
  STATUS-vir row 845 S3 PROBE (PREDICTIONS-DN-S3 SP1; not a result): where `vrunVJ` stops in each stepped block of musl v1.1.2's
  OUTER WALK over its hardened term (T's blocks 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 24, 25, 29), and the exact form of the
  stepped values there. Each example steps one block from GreenDnJ's `TDn` with the slot forms S3's lemmas will use (len, i as
  `ofInt 32`; end, src, p, dend, dest.addr as offsets), prints the goals, and ends in `sorry`. Nothing here is proved.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDnJ2

namespace Brownfield.DNV
open VIRC VIRL1 VIRL2

section
variable (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (o : Int × List Int)
  (s_space s_retval s_space_addr s_j : BitVec 32) (s_cond : BitVec 32) (s_end s_src : Int)
  (en src p cap d ln iv : Int) (g : Int → Int)

-- b7 for.cond: sext i, ofInt 64 end, cmp slt 64
example : TDn base dest Lb Ld fb gd o 7 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 7 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b8 for.body: base's cell p, poison join, ofInt 8, zext, and 0xc0, eq 0
example (hp0 : 0 ≤ p) (hpL : p < (Lb : Int)) (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255) :
    TDn base dest Lb Ld fb gd o 8 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 8 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b9 if.then6: p + 1 = end on two Ints
example : TDn base dest Lb Ld fb gd o 9 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 9 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b11 if.end11: cells p and p + 1, the checked shl, or, len slt 0
example (hp0 : 0 ≤ p) (hpL : p + 1 < (Lb : Int)) (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255)
    (hb1 : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255) :
    TDn base dest Lb Ld fb gd o 11 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 11 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b12 if.then18: len := trunc (ofInt 64 (p + 2 - src))
example : TDn base dest Lb Ld fb gd o 12 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 12 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b13 if.end24: sext j, ofInt 64 end, cmp sle 64
example (jn : Int) : TDn base dest Lb Ld fb gd o 13 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv)
    (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 13 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b15 if.end32: p := 0 + toIntS (sext j); probe base's cell p − 1 unless p = 0
example (jn : Int) : TDn base dest Lb Ld fb gd o 15 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv)
    (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 15 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b16 if.else: base's cell p again, eq 0 (8 bits)
example (hp0 : 0 ≤ p) (hpL : p < (Lb : Int)) (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255) :
    TDn base dest Lb Ld fb gd o 16 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 16 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b17 if.then36: base's cell p again, zext, chk addNsw + 1, sext, ofInt 64 (end − p), cmp sle 64
example (hp0 : 0 ≤ p) (hpL : p < (Lb : Int)) (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255) :
    TDn base dest Lb Ld fb gd o 17 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 17 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b18 lor.lhs.false44: sext j, ofInt 64 (dend − dest), cmp slt 64
example (jn : Int) : TDn base dest Lb Ld fb gd o 18 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv)
    (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 18 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b24 if.else61: len slt 0
example : TDn base dest Lb Ld fb gd o 24 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 24 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b25 if.then64: len := trunc (ofInt 64 (p + 1 - src))
example : TDn base dest Lb Ld fb gd o 25 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 25 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

-- b29 for.inc: chk addNsw i + 2
example : TDn base dest Lb Ld fb gd o 29 s_space s_retval s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) s_j en src p cap d
    s_cond s_end s_src g := by
  unfold TDn; refine goDn 29 rfl rfl rfl ?_; vrunVJ FatDn_subst
  trace_state
  all_goals sorry

end

end Brownfield.DNV
