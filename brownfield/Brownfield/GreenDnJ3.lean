/-
  STATUS-vir row 845 (PREDICTIONS-DN-S3; PRICE-MUSL-DN-0B stage S3): musl v1.1.2's OUTER WALK over its hardened term, in
  GreenDnJ's `TDn` form: from block 7 (`for.cond`, i < end − base) through the pointer branch (b8 → b9 → b11 → b12/b13 → b15),
  the label branch (b16 → b17 → b18 → b20 → S2's `d21` → b27), the zero byte (b24 → b25/b26 → b31), the counter (b28 → b29) and
  every −1 exit (b10, b14, b19, b30), by induction on `DNS.walk`'s fuel: `walk7`.
  The stepper runs each block to its test; `ite_cases` splits the test, and a read-back lemma turns the stepped Boolean into the
  Int fact (the signed guards: `sext (ofInt 32 a)` keeps a, and `slt`/`sle` on in-range values are `<`/`≤`). The two checked
  adds are one hand `mopR` each; the checked `shl` needs no fact (its amount is the constant 8). No stepper rule is added.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDnJ2

namespace Brownfield.DNV
open VIRC VIRL1 VIRL2

/-! ## The spec's message and cells -/

/-- `msgOf`'s range is coerced `List Nat → List Int` through the List monad (`flatMap` of singletons): as one plain map. -/
theorem msgOf_eq (base : Int) (fb : Int → Int) (en : Int) :
    msgOf base fb en = (List.range en.toNat).map (fun k : Nat => fb (base + (k : Int))) := by
  show List.map (fun k : Int => fb (base + k)) ((List.range en.toNat).flatMap (fun (a : Nat) => [(a : Int)])) = _
  rw [← List.map_eq_flatMap, List.map_map]
  all_goals rfl

/-- The spec's message cell q (0 ≤ q < en) is base's cell q. -/
theorem msgOf_getD (base : Int) (fb : Int → Int) (en q : Int) (h0 : 0 ≤ q) (h1 : q < en) :
    (msgOf base fb en).getD q.toNat 0 = fb (base + q) := by
  rw [msgOf_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp [Int.toNat_of_nonneg h0]

theorem dnCells_length (base : Int) (fb : Int → Int) : ∀ (k : Nat) (p : Int), (dnCells base p fb k).length = k
  | 0, _ => rfl
  | k + 1, p => by rw [dnCells_succ, List.length_cons, dnCells_length base fb k (p + 1)]

/-- S2's copied cells are the spec's label cells (`List.range` over the message). -/
theorem dnCells_spec (base : Int) (fb : Int → Int) (en : Int) :
    ∀ (k : Nat) (p : Int), 0 ≤ p → p + k < en →
      dnCells base p fb k = (List.range k).map (fun i => (msgOf base fb en).getD (p.toNat + 1 + i) 0) := by
  intro k
  induction k with
  | zero => intro p _ _; simp [dnCells]
  | succ k ih =>
    intro p hp hk
    rw [dnCells_succ, ih (p + 1) (by omega) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [show p.toNat + 1 + 0 = (p + 1).toNat by omega, msgOf_getD base fb en (p + 1) (by omega) (by omega)]
    · congr 1
      funext i
      simp only [Function.comp_apply]
      congr 1
      omega

/-- The spec's pointer offset `((b &&& 0x3F) <<< 8) ||| b₁`, over two cells. -/
def jOf (x y : Int) : Int := (((x.toNat &&& 0x3F) <<< 8 ||| y.toNat : Nat) : Int)

theorem ptrN (a y : Nat) (hy : y < 256) : a <<< 8 ||| y = a * 256 + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show y < 2 ^ 8 by simp only [Nat.reducePow]; omega), Nat.shiftLeft_eq]

theorem ptrM (a y : Nat) (hy : y < 256) : a * 256 ||| y = a * 256 + y := by
  have h := ptrN a y hy
  rwa [Nat.shiftLeft_eq, show (2 : Nat) ^ 8 = 256 from rfl] at h

theorem jOf_lt (x y : Int) (hy0 : 0 ≤ y) (hy1 : y ≤ 255) : 0 ≤ jOf x y ∧ jOf x y < 16384 := by
  have ha : x.toNat &&& 63 ≤ 63 := Nat.and_le_right
  have hN := ptrN (x.toNat &&& 63) y.toNat (by omega)
  unfold jOf
  rw [hN]
  omega

/-! ## Read-backs: each stepped test or value, in the Int form the spec reads -/

theorem sxI (x : BitVec 32) : (x.signExtend 64).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by decide)

/-- b7: `sext i < end` (signed 64). -/
theorem sx_slt {a e : Int} (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (he1 : -9223372036854775808 ≤ e)
    (he2 : e < 9223372036854775808) :
    ((BitVec.ofInt 32 a).signExtend 64).slt (BitVec.ofInt 64 e) = decide (a < e) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, sxI, toInt32 ha1 ha2, toInt64 he1 he2]

/-- b13, b17: `e ≤ sext a` (signed 64). -/
theorem sle_sx {a e : Int} (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (he1 : -9223372036854775808 ≤ e)
    (he2 : e < 9223372036854775808) :
    (BitVec.ofInt 64 e).sle ((BitVec.ofInt 32 a).signExtend 64) = decide (e ≤ a) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.sle_iff_toInt_le, sxI, toInt32 ha1 ha2, toInt64 he1 he2]

/-- b18: `e < sext a` (signed 64). -/
theorem slt_sx {a e : Int} (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (he1 : -9223372036854775808 ≤ e)
    (he2 : e < 9223372036854775808) :
    (BitVec.ofInt 64 e).slt ((BitVec.ofInt 32 a).signExtend 64) = decide (e < a) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, sxI, toInt32 ha1 ha2, toInt64 he1 he2]

/-- b11, b24: `len < 0` (signed 32). -/
theorem slt0 {a : Int} (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) :
    (BitVec.ofInt 32 a).slt 0#32 = decide (a < 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, toInt32 ha1 ha2, BitVec.toInt_zero]

/-- b8's test (`zext`, `and 0xc0`, `== 0`) over the 256 bytes. -/
theorem rd_hi (x : BitVec 8) : decide (BitVec.setWidth 32 x &&& 192#32 = 0#32) = decide (x.toNat &&& 192 = 0) :=
  Brownfield.SU.rd8 (f := fun x => decide (BitVec.setWidth 32 x &&& 192#32 = 0#32)) (g := fun k => decide (k &&& 192 = 0))
    (by decide +kernel) x

theorem hi_rb {b : Int} (h0 : 0 ≤ b) (h1 : b ≤ 255) :
    (!decide (BitVec.setWidth 32 (BitVec.ofInt 8 b) &&& 192#32 = 0#32)) = !decide (b.toNat &&& 192 = 0) := by
  rw [rd_hi, toNat8 h0 h1]

/-- b16's test (`== 0` on the byte). -/
theorem z8_rb {b : Int} (h0 : 0 ≤ b) (h1 : b ≤ 255) : (!decide (BitVec.ofInt 8 b = 0#8)) = !decide (b = 0) := by
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    rw [toNat8 h0 h1] at h2
    simp at h2
    omega
  · intro h; subst h; decide

/-- b11's value: the pointer offset from cells p and p + 1 is `jOf`. -/
theorem ptrJ {x y : Int} (hx0 : 0 ≤ x) (hx1 : x ≤ 255) (hy0 : 0 ≤ y) (hy1 : y ≤ 255) :
    (BitVec.setWidth 32 (BitVec.ofInt 8 x) &&& 63#32) <<< 8 ||| BitVec.setWidth 32 (BitVec.ofInt 8 y)
      = BitVec.ofInt 32 (jOf x y) := by
  have ha : x.toNat &&& 63 ≤ 63 := Nat.and_le_right
  have hN := ptrN (x.toNat &&& 63) y.toNat (by omega)
  have h1 : (BitVec.setWidth 32 (BitVec.ofInt 8 x) &&& 63#32).toNat = x.toNat &&& 63 := by
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, toNat8 hx0 hx1, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [Nat.mod_eq_of_lt (show x.toNat < 4294967296 by omega)]
  have h2 : ((BitVec.setWidth 32 (BitVec.ofInt 8 x) &&& 63#32) <<< 8).toNat = (x.toNat &&& 63) * 256 := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
    simp only [Nat.reducePow]
    omega
  have h3 : (BitVec.setWidth 32 (BitVec.ofInt 8 y)).toNat = y.toNat := by
    simp only [BitVec.toNat_setWidth, toNat8 hy0 hy1, Nat.reducePow]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, h2, h3, ptrM (x.toNat &&& 63) y.toNat (by omega), BitVec.toNat_ofInt]
  unfold jOf
  rw [hN]
  simp only [Nat.reducePow]
  omega

/-- b12, b25: `trunc 64→32` of an `ofInt 64` is the `ofInt 32`. -/
theorem trunc64 (v : Int) : BitVec.setWidth 32 (BitVec.ofInt 64 v) = BitVec.ofInt 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, Nat.reducePow]
  omega

theorem toNat32 {a : Int} (h0 : 0 ≤ a) (h1 : a < 4294967296) : (BitVec.ofInt 32 a).toNat = a.toNat := by
  simp only [BitVec.toNat_ofInt, Nat.reducePow]
  omega

theorem zx8 {c : Int} (h1 : 0 ≤ c) (h2 : c ≤ 255) : (BitVec.ofInt 8 c).setWidth 32 = BitVec.ofInt 32 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat8 h1 h2, BitVec.toNat_ofInt]
  have : c % ((2 ^ 32 : Nat) : Int) = c := Int.emod_eq_of_lt h1 (by omega)
  rw [this]; omega

/-- b17's checked `zext b + 1`. -/
theorem addNswZ1 {c : Int} (h1 : 0 ≤ c) (h2 : c ≤ 255) :
    (MOp.chk .addNsw .w32).apply [.bits .w32 ((BitVec.ofInt 8 c).setWidth 32), .bits .w32 (BitVec.ofNat Width.w32.n 1)]
      = some (.bits .w32 (BitVec.ofInt 32 (c + 1))) := by
  rw [zx8 h1 h2, show BitVec.ofNat Width.w32.n 1 = BitVec.ofInt 32 1 by decide]
  exact addNsw32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- b29's checked `i + 2`. -/
theorem addNsw2 {a : Int} (h1 : 0 ≤ a) (h2 : a + 2 < 2147483648) :
    (MOp.chk .addNsw .w32).apply [.bits .w32 (BitVec.ofInt 32 a), .bits .w32 (BitVec.ofNat Width.w32.n 2)]
      = some (.bits .w32 (BitVec.ofInt 32 (a + 2))) := by
  rw [show BitVec.ofNat Width.w32.n 2 = BitVec.ofInt 32 2 by decide]
  exact addNsw32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- T's −1 constant, as `ofInt`. -/
theorem m1_eq : (BitVec.ofNat Width.w32.n 4294967295 : BitVec 32) = BitVec.ofInt 32 (-1) := by decide

/-! ## The blocks, in CPS (one declaration each); the slots end, src and dend are the walk's fixed `en`, `src`, `cap` -/

section
variable {base dest : Int} {Lb Ld : Nat} {fb gd : Int → Int} {o : Int × List Int}
  {s_space s_space_addr s_cond : BitVec 32} {s_end s_src : Int} {en src cap : Int}

/-- Block 31 with retval −1: o is (−1, out) and dest holds out. -/
theorem dM1 {R L I J : BitVec 32} {p d : Int} {out : List Int} {g : Int → Int}
    (hR : R = BitVec.ofInt 32 (-1)) (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn base dest Lb Ld fb gd o 31 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  subst hR ho hg
  exact d31 base dest Lb Ld fb gd (-1, out) s_space s_space_addr L I J en src p cap d s_cond s_end s_src

/-- Block 10 (`if.then10`, p + 1 = end): retval := −1. -/
theorem d10 {R L I J : BitVec 32} {p d : Int} {out : List Int} {g : Int → Int}
    (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn base dest Lb Ld fb gd o 10 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 10 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn (dM1 m1_eq ho hg) rfl rfl

/-- Block 14 (`if.then31`, j ≥ end): retval := −1. -/
theorem d14 {R L I J : BitVec 32} {p d : Int} {out : List Int} {g : Int → Int}
    (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn base dest Lb Ld fb gd o 14 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 14 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn (dM1 m1_eq ho hg) rfl rfl

/-- Block 19 (`if.then51`, no room for the label): retval := −1. -/
theorem d19 {R L I J : BitVec 32} {p d : Int} {out : List Int} {g : Int → Int}
    (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn base dest Lb Ld fb gd o 19 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 19 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn (dM1 m1_eq ho hg) rfl rfl

/-- Block 30 (`for.end`, the counter's exit): retval := −1. -/
theorem d30 {R L I J : BitVec 32} {p d : Int} {out : List Int} {g : Int → Int}
    (ho : o = (-1, out)) (hg : g = dnPut dest out gd) :
    TDn base dest Lb Ld fb gd o 30 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 30 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn (dM1 m1_eq ho hg) rfl rfl

/-- Block 20 (`if.end52`): on to S2's block 21. -/
theorem d20 {R L I J : BitVec 32} {p d : Int} {g : Int → Int}
    (H : TDn base dest Lb Ld fb gd o 21 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 20 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 20 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn H rfl rfl

/-- Block 27 (`if.end71`): on to block 28. -/
theorem d27 {R L I J : BitVec 32} {p d : Int} {g : Int → Int}
    (H : TDn base dest Lb Ld fb gd o 28 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 27 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 27 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn H rfl rfl

/-- Block 28 (`if.end72`): on to block 29. -/
theorem d28 {R L I J : BitVec 32} {p d : Int} {g : Int → Int}
    (H : TDn base dest Lb Ld fb gd o 29 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 28 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 28 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn H rfl rfl

/-- Block 29 (`for.inc`): the checked `i + 2` by hand, then block 7. -/
theorem d29 {R L J : BitVec 32} {iv p d : Int} {g : Int → Int} (hi0 : 0 ≤ iv) (hi1 : iv + 2 < 2147483648)
    (H : TDn base dest Lb Ld fb gd o 7 s_space R s_space_addr L (BitVec.ofInt 32 (iv + 2)) J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 29 s_space R s_space_addr L (BitVec.ofInt 32 iv) J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 29 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine mopR (vs := [.const (.bits .w32 (BitVec.ofInt 32 iv)), .const (.bits .w32 (BitVec.ofNat Width.w32.n 2))])
    (c := .bits .w32 (BitVec.ofInt 32 (iv + 2))) rfl
    (by rw [constsOf_two, Option.bind_some]; exact addNsw2 hi0 hi1) ?_
  vrunVJ FatDn_subst
  exact jDn H rfl rfl

/-- Block 7 (`for.cond`): `i < end − base` (signed 64): block 8, else block 30. -/
theorem d7 {R L J : BitVec 32} {iv p d : Int} {g : Int → Int} (hi0 : 0 ≤ iv) (hi1 : iv < 2147483648) (he0 : 0 ≤ en)
    (he1 : en < 2147483648)
    (H8 : iv < en → TDn base dest Lb Ld fb gd o 8 s_space R s_space_addr L (BitVec.ofInt 32 iv) J en src p cap d s_cond s_end s_src g)
    (H30 : ¬ iv < en → TDn base dest Lb Ld fb gd o 30 s_space R s_space_addr L (BitVec.ofInt 32 iv) J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 7 s_space R s_space_addr L (BitVec.ofInt 32 iv) J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 7 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H8 (by
      have h := of_decide_eq_true ((sx_slt (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl
  · exact jDn (H30 (by
      have h := of_decide_eq_false ((sx_slt (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl

/-- Block 8 (`for.body`, `*p & 0xc0`): base's cell p and its poison join; block 9 (a pointer), else block 16. -/
theorem d8 {R L I J : BitVec 32} {p d : Int} {g : Int → Int} (hp0 : 0 ≤ p) (hpL : p < (Lb : Int))
    (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255)
    (H9 : (fb (base + p)).toNat &&& 192 ≠ 0 →
      TDn base dest Lb Ld fb gd o 9 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g)
    (H16 : (fb (base + p)).toNat &&& 192 = 0 →
      TDn base dest Lb Ld fb gd o 16 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 8 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 8 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H9 (by have h := (hi_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl
  · exact jDn (H16 (by have h := (hi_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl

/-- Block 9 (`if.then6`, `p + 1 == end`): block 10, else block 11. -/
theorem d9 {R L I J : BitVec 32} {p d : Int} {g : Int → Int}
    (H10 : p + 1 = en → TDn base dest Lb Ld fb gd o 10 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g)
    (H11 : p + 1 ≠ en → TDn base dest Lb Ld fb gd o 11 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 9 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 9 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H10 (by simpa using hc)) rfl rfl
  · exact jDn (H11 (by simpa using hc)) rfl rfl

/-- Block 11 (`if.end11`, FLAGGED): cells p and p + 1, j := `((p[0] & 0x3f) << 8) | p[1]` (the checked shl steps unaided),
  then `len < 0`: block 12, else block 13; j is `jOf` of the two cells. -/
theorem d11 {R I J : BitVec 32} {ln p d : Int} {g : Int → Int} (hl1 : -2147483648 ≤ ln) (hl2 : ln < 2147483648)
    (hp0 : 0 ≤ p) (hpL : p + 1 < (Lb : Int)) (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255)
    (hb1 : 0 ≤ fb (base + (p + 1)) ∧ fb (base + (p + 1)) ≤ 255)
    (H12 : ln < 0 → ∀ J' : BitVec 32, J' = BitVec.ofInt 32 (jOf (fb (base + p)) (fb (base + (p + 1)))) →
      TDn base dest Lb Ld fb gd o 12 s_space R s_space_addr (BitVec.ofInt 32 ln) I J' en src p cap d s_cond s_end s_src g)
    (H13 : ¬ ln < 0 → ∀ J' : BitVec 32, J' = BitVec.ofInt 32 (jOf (fb (base + p)) (fb (base + (p + 1)))) →
      TDn base dest Lb Ld fb gd o 13 s_space R s_space_addr (BitVec.ofInt 32 ln) I J' en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 11 s_space R s_space_addr (BitVec.ofInt 32 ln) I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 11 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H12 (of_decide_eq_true ((slt0 hl1 hl2).symm.trans hc)) _
      (by first | exact ptrJ hb.1 hb.2 hb1.1 hb1.2 | (simp only [Int.add_zero]; exact ptrJ hb.1 hb.2 hb1.1 hb1.2))) rfl rfl
  · exact jDn (H13 (of_decide_eq_false ((slt0 hl1 hl2).symm.trans hc)) _
      (by first | exact ptrJ hb.1 hb.2 hb1.1 hb1.2 | (simp only [Int.add_zero]; exact ptrJ hb.1 hb.2 hb1.1 hb1.2))) rfl rfl

/-- Block 12 (`if.then18`): len := `trunc (ofInt 64 (p + 2 − src))`, then block 13. -/
theorem d12 {R L I J : BitVec 32} {p d : Int} {g : Int → Int}
    (H13 : ∀ L' : BitVec 32, L' = BitVec.ofInt 32 (p + 2 - src) →
      TDn base dest Lb Ld fb gd o 13 s_space R s_space_addr L' I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 12 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 12 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn (H13 _ (by exact trunc64 _)) rfl rfl

/-- Block 13 (`if.end24`, `j >= end − base`, signed 64): block 14, else block 15. -/
theorem d13 {R L I : BitVec 32} {jn p d : Int} {g : Int → Int} (hj0 : 0 ≤ jn) (hj1 : jn < 2147483648) (he0 : 0 ≤ en)
    (he1 : en < 2147483648)
    (H14 : en ≤ jn → TDn base dest Lb Ld fb gd o 14 s_space R s_space_addr L I (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g)
    (H15 : ¬ en ≤ jn → TDn base dest Lb Ld fb gd o 15 s_space R s_space_addr L I (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 13 s_space R s_space_addr L I (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 13 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H14 (by
      have h := of_decide_eq_true ((sle_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl
  · exact jDn (H15 (by
      have h := of_decide_eq_false ((sle_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl

/-- Block 15 (`if.end32`, `p = base + j`): j's `sext` and `toIntS` by hand, movechk's probe of base's cell j − 1 unless j = 0,
  then block 28 with p = j. -/
theorem d15 {R L I : BitVec 32} {jn p d : Int} {g : Int → Int} (hj0 : 0 ≤ jn) (hjL : jn ≤ (Lb : Int)) (hj1 : jn < 2147483648)
    (H28 : ∀ p' : Int, p' = jn →
      TDn base dest Lb Ld fb gd o 28 s_space R s_space_addr L I (BitVec.ofInt 32 jn) en src p' cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 15 s_space R s_space_addr L I (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 15 rfl rfl rfl ?_; vnorm FatDn_subst
  refine mopR (vs := [.const (.bits .w32 (BitVec.ofInt 32 jn))]) (c := .bits .w64 (BitVec.ofInt 64 jn)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
  vnorm FatDn_subst
  refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 jn))]) (c := .int jn) rfl
    (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
  vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H28 _ (by omega)) rfl rfl
  · have hj : jn ≠ 0 := by simpa using hc
    vrunVJ FatDn_subst
    exact jDn (H28 _ (by omega)) rfl rfl

/-- Block 16 (`if.else`, `*p`): base's cell p again; block 17 (a label), else block 24 (the end). -/
theorem d16 {R L I J : BitVec 32} {p d : Int} {g : Int → Int} (hp0 : 0 ≤ p) (hpL : p < (Lb : Int))
    (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255)
    (H17 : fb (base + p) ≠ 0 → TDn base dest Lb Ld fb gd o 17 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g)
    (H24 : fb (base + p) = 0 → TDn base dest Lb Ld fb gd o 24 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 16 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 16 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H17 (by have h := (z8_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl
  · exact jDn (H24 (by have h := (z8_rb hb.1 hb.2).symm.trans hc; simpa using h)) rfl rfl

/-- Block 17 (`if.then36`, `j = *p + 1; j >= end − p`): the checked add by hand; block 19, else block 18, j := b + 1. -/
theorem d17 {R L I J : BitVec 32} {p d : Int} {g : Int → Int} (hp0 : 0 ≤ p) (hpL : p < (Lb : Int)) (he0 : 0 ≤ en)
    (he1 : en < 2147483648) (hpe : p ≤ en) (hb : 0 ≤ fb (base + p) ∧ fb (base + p) ≤ 255)
    (H19 : en - p ≤ fb (base + p) + 1 → TDn base dest Lb Ld fb gd o 19 s_space R s_space_addr L I
      (BitVec.ofInt 32 (fb (base + p) + 1)) en src p cap d s_cond s_end s_src g)
    (H18 : ¬ en - p ≤ fb (base + p) + 1 → TDn base dest Lb Ld fb gd o 18 s_space R s_space_addr L I
      (BitVec.ofInt 32 (fb (base + p) + 1)) en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 17 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 17 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine mopR (vs := [.const (.bits .w32 ((BitVec.ofInt 8 (fb (base + p))).setWidth 32)),
      .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))])
    (c := .bits .w32 (BitVec.ofInt 32 (fb (base + p) + 1))) rfl
    (by rw [constsOf_two, Option.bind_some]; exact addNswZ1 hb.1 hb.2) ?_
  vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H19 (by
      have h := of_decide_eq_true ((sle_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl
  · exact jDn (H18 (by
      have h := of_decide_eq_false ((sle_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl

/-- Block 18 (`lor.lhs.false44`, `j > dend − dest`, signed 64): block 19, else block 20. -/
theorem d18 {R L I : BitVec 32} {jn p d : Int} {g : Int → Int} (hj0 : 0 ≤ jn) (hj1 : jn < 2147483648)
    (hc0 : -9223372036854775808 ≤ cap - d) (hc1 : cap - d < 9223372036854775808)
    (H19 : cap - d < jn → TDn base dest Lb Ld fb gd o 19 s_space R s_space_addr L I (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g)
    (H20 : ¬ cap - d < jn → TDn base dest Lb Ld fb gd o 20 s_space R s_space_addr L I (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 18 s_space R s_space_addr L I (BitVec.ofInt 32 jn) en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 18 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H19 (by
      have h := of_decide_eq_true ((slt_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl
  · exact jDn (H20 (by
      have h := of_decide_eq_false ((slt_sx (by omega) (by omega) (by omega) (by omega)).symm.trans hc); omega)) rfl rfl

/-- Block 24 (`if.else61`, the zero byte; `len < 0`): block 25, else block 26. -/
theorem d24 {R I J : BitVec 32} {ln p d : Int} {g : Int → Int} (hl1 : -2147483648 ≤ ln) (hl2 : ln < 2147483648)
    (H25 : ln < 0 → TDn base dest Lb Ld fb gd o 25 s_space R s_space_addr (BitVec.ofInt 32 ln) I J en src p cap d s_cond s_end s_src g)
    (H26 : ¬ ln < 0 → TDn base dest Lb Ld fb gd o 26 s_space R s_space_addr (BitVec.ofInt 32 ln) I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 24 s_space R s_space_addr (BitVec.ofInt 32 ln) I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 24 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jDn (H25 (of_decide_eq_true ((slt0 hl1 hl2).symm.trans hc))) rfl rfl
  · exact jDn (H26 (of_decide_eq_false ((slt0 hl1 hl2).symm.trans hc))) rfl rfl

/-- Block 25 (`if.then64`): len := `trunc (ofInt 64 (p + 1 − src))`, then block 26. -/
theorem d25 {R L I J : BitVec 32} {p d : Int} {g : Int → Int}
    (H26 : ∀ L' : BitVec 32, L' = BitVec.ofInt 32 (p + 1 - src) →
      TDn base dest Lb Ld fb gd o 26 s_space R s_space_addr L' I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 25 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 25 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn (H26 _ (by exact trunc64 _)) rfl rfl

/-- Block 26 (`if.end70`): retval := len, then block 31. -/
theorem d26 {R L I J : BitVec 32} {p d : Int} {g : Int → Int}
    (H31 : TDn base dest Lb Ld fb gd o 31 s_space L s_space_addr L I J en src p cap d s_cond s_end s_src g) :
    TDn base dest Lb Ld fb gd o 26 s_space R s_space_addr L I J en src p cap d s_cond s_end s_src g := by
  unfold TDn; refine goDn 26 rfl rfl rfl ?_; vrunVJ FatDn_subst
  exact jDn H31 rfl rfl

/-! ## ROW 845's WALK: block 7 onward, by induction on the fuel -/

/-- ROW 845's LEMMA. At block 7 with the counter i, the fuel n = (en − i + 1) / 2, the read offset p, dest holding `out` from
  its base (dest.addr = |out|, dend = cap), len = ln (−1 while unset), the term ends in PostDn for o = the spec's walk from
  (n, p, out, ln). Under `Bytes`, en ≤ Lb, MsgLen, 0 ≤ src, cap ≤ Ld and cap ≤ 254 (the spec's clamp: b18's `dend − dest`
  is read as a signed 64-bit value); CPS-free (every exit reaches block 31). -/
theorem walk7 (hbyte : Bytes base Lb fb) (hLb : en ≤ (Lb : Int)) (hmsg : en ≤ 65535) (hsrc : 0 ≤ src)
    (hcapL : cap ≤ (Ld : Int)) (hcap : cap ≤ 254) :
    ∀ (n : Nat) (iv p ln : Int) (out : List Int) (R J : BitVec 32) (g : Int → Int),
      (en - iv + 1) / 2 = (n : Int) → 0 ≤ iv → iv ≤ en + 1 → 0 ≤ p → p < en → (out.length : Int) ≤ cap →
      -1 ≤ ln → ln ≤ en + 1 → (ln < 0 → src ≤ p) → g = dnPut dest out gd →
      DNS.walk (msgOf base fb en) en src cap n p out ln = o →
      TDn base dest Lb Ld fb gd o 7 s_space R s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) J en src p cap
        (out.length : Int) s_cond s_end s_src g := by
  intro n
  induction n with
  | zero =>
    intro iv p ln out R J g hn hi0 hi1 hp0 hpe hd hl0 hl1 hls hg hw
    simp only [DNS.walk] at hw
    exact d7 hi0 (by omega) (by omega) (by omega) (fun h => absurd h (by omega)) (fun _ => d30 hw.symm hg)
  | succ n ih =>
    intro iv p ln out R J g hn hi0 hi1 hp0 hpe hd hl0 hl1 hls hg hw
    have hb := hbyte p hp0 (by omega)
    simp only [DNS.walk] at hw
    rw [msgOf_getD base fb en p hp0 hpe] at hw
    refine d7 hi0 (by omega) (by omega) (by omega) (fun _ => ?_) (fun h => absurd (show iv < en by omega) h)
    refine d8 hp0 (by omega) hb (fun hhi => ?_) (fun hhi => ?_)
    · -- a pointer
      rw [if_pos hhi] at hw
      refine d9 (fun he => ?_) (fun he => ?_)
      · rw [if_pos he] at hw
        exact d10 hw.symm hg
      · rw [if_neg he] at hw
        have hb1 := hbyte (p + 1) (by omega) (by omega)
        rw [msgOf_getD base fb en (p + 1) (by omega) (by omega),
          show ((((fb (base + p)).toNat &&& 0x3F) <<< 8 ||| (fb (base + (p + 1))).toNat : Nat) : Int)
            = jOf (fb (base + p)) (fb (base + (p + 1))) from rfl] at hw
        have hj := jOf_lt (fb (base + p)) (fb (base + (p + 1))) hb1.1 hb1.2
        refine d11 (by omega) (by omega) hp0 (by omega) hb hb1 (fun hneg J' hJ' => ?_) (fun hneg J' hJ' => ?_)
        · subst hJ'
          rw [if_pos hneg] at hw
          refine d12 (fun L' hL' => ?_)
          subst hL'
          refine d13 hj.1 (by omega) (by omega) (by omega) (fun hge => ?_) (fun hge => ?_)
          · rw [if_pos (show jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hw
            exact d14 hw.symm hg
          · rw [if_neg (show ¬ jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hw
            refine d15 hj.1 (by omega) (by omega) (fun p' hp' => ?_)
            subst hp'
            refine d28 (d29 (by omega) (by omega) ?_)
            have hsp := hls hneg
            exact ih (iv + 2) _ (p + 2 - src) out R _ g (by omega) (by omega) (by omega) hj.1 (by omega) hd
              (by omega) (by omega) (fun h => absurd h (by omega)) hg hw
        · subst hJ'
          rw [if_neg hneg] at hw
          refine d13 hj.1 (by omega) (by omega) (by omega) (fun hge => ?_) (fun hge => ?_)
          · rw [if_pos (show jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hw
            exact d14 hw.symm hg
          · rw [if_neg (show ¬ jOf (fb (base + p)) (fb (base + (p + 1))) ≥ en by omega)] at hw
            refine d15 hj.1 (by omega) (by omega) (fun p' hp' => ?_)
            subst hp'
            refine d28 (d29 (by omega) (by omega) ?_)
            exact ih (iv + 2) _ ln out R _ g (by omega) (by omega) (by omega) hj.1 (by omega) hd
              hl0 hl1 (fun h => absurd h hneg) hg hw
    · -- a label, or the end
      rw [if_neg (fun h => h hhi)] at hw
      refine d16 hp0 (by omega) hb (fun hnz => ?_) (fun hz => ?_)
      · -- a label of k = *p bytes
        rw [if_pos (show (fb (base + p)).toNat ≠ 0 by omega)] at hw
        refine d17 hp0 (by omega) (by omega) (by omega) (by omega) hb (fun hr => ?_) (fun hr => ?_)
        · rw [if_pos (show ((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
              ((fb (base + p)).toNat : Int) + 1 > cap - (out.length : Int) from Or.inl (by omega))] at hw
          exact d19 hw.symm hg
        · refine d18 (by omega) (by omega) (by omega) (by omega) (fun hr' => ?_) (fun hr' => ?_)
          · rw [if_pos (show ((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
                ((fb (base + p)).toNat : Int) + 1 > cap - (out.length : Int) from Or.inr (by omega))] at hw
            exact d19 hw.symm hg
          · rw [if_neg (show ¬ (((fb (base + p)).toNat : Int) + 1 ≥ en - p ∨
                ((fb (base + p)).toNat : Int) + 1 > cap - (out.length : Int)) by omega)] at hw
            refine d20 ?_
            have hP : p + ((fb (base + p)).toNat : Int) + 1 < en := by omega
            refine d21 base dest Lb Ld fb gd o s_space R s_space_addr (BitVec.ofInt 32 ln) (BitVec.ofInt 32 iv) en src cap
              s_cond s_end s_src hbyte (p + ((fb (base + p)).toNat : Int) + 1)
              ((out.length : Int) + ((fb (base + p)).toNat : Int) + 1)
              (out ++ dnCells base p fb (fb (base + p)).toNat ++ [dnTail (fb (base + (p + ((fb (base + p)).toNat : Int) + 1)))])
              (by omega) (by omega) (fun j p' d' g' hp' hd' hg' => ?_) (fb (base + p)).toNat _ p _ out g
              (by rw [toNat32 (a := fb (base + p) + 1) (by omega) (by omega)]; omega)
              (by rw [toNat32 (a := fb (base + p) + 1) (by omega) (by omega)]; omega)
              rfl rfl rfl hp0 rfl hg
            subst hp' hd'
            have hW : out ++ dnCells base p fb (fb (base + p)).toNat
                ++ [dnTail (fb (base + (p + ((fb (base + p)).toNat : Int) + 1)))]
                = out ++ (List.range (fb (base + p)).toNat).map (fun k => (msgOf base fb en).getD (p.toNat + 1 + k) 0)
                  ++ [if (msgOf base fb en).getD (p + ((fb (base + p)).toNat : Int) + 1).toNat 0 ≠ 0 then 46 else 0] := by
              rw [dnCells_spec base fb en (fb (base + p)).toNat p hp0 (by omega),
                msgOf_getD base fb en (p + ((fb (base + p)).toNat : Int) + 1) (by omega) hP]
              all_goals rfl
            have hlen : ((out ++ (List.range (fb (base + p)).toNat).map (fun k => (msgOf base fb en).getD (p.toNat + 1 + k) 0)
                ++ [if (msgOf base fb en).getD (p + ((fb (base + p)).toNat : Int) + 1).toNat 0 ≠ 0 then 46 else 0]).length : Int)
                = (out.length : Int) + ((fb (base + p)).toNat : Int) + 1 := by
              simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
              omega
            refine d27 (d28 (d29 (by omega) (by omega) ?_))
            have h7 := ih (iv + 2) _ ln _ R j g' (by omega) (by omega) (by omega) (by omega) hP (by rw [hlen]; omega)
              hl0 hl1 (fun h => by have := hls h; omega) (by rw [hg', hW]) hw
            rwa [hlen] at h7
      · -- the zero byte: the name ends
        rw [if_neg (show ¬ ((fb (base + p)).toNat ≠ 0) by omega)] at hw
        refine d24 (by omega) (by omega) (fun hneg => ?_) (fun hneg => ?_)
        · rw [if_pos hneg] at hw
          refine d25 (fun L' hL' => ?_)
          subst hL' hw hg
          exact d26 (d31 base dest Lb Ld fb gd _ s_space s_space_addr _ _ _ en src p cap _ s_cond s_end s_src)
        · rw [if_neg hneg] at hw
          subst hw hg
          exact d26 (d31 base dest Lb Ld fb gd _ s_space s_space_addr _ _ _ en src p cap _ s_cond s_end s_src)

end

end Brownfield.DNV

#print axioms Brownfield.DNV.msgOf_getD
#print axioms Brownfield.DNV.dnCells_spec
#print axioms Brownfield.DNV.jOf_lt
#print axioms Brownfield.DNV.sx_slt
#print axioms Brownfield.DNV.sle_sx
#print axioms Brownfield.DNV.slt_sx
#print axioms Brownfield.DNV.slt0
#print axioms Brownfield.DNV.hi_rb
#print axioms Brownfield.DNV.z8_rb
#print axioms Brownfield.DNV.ptrJ
#print axioms Brownfield.DNV.trunc64
#print axioms Brownfield.DNV.addNswZ1
#print axioms Brownfield.DNV.addNsw2
#print axioms Brownfield.DNV.d7
#print axioms Brownfield.DNV.d8
#print axioms Brownfield.DNV.d11
#print axioms Brownfield.DNV.d13
#print axioms Brownfield.DNV.d15
#print axioms Brownfield.DNV.d17
#print axioms Brownfield.DNV.d18
#print axioms Brownfield.DNV.walk7
