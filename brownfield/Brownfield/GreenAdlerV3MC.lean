/-
  STATUS-vir row 534 stage 3 (PREDICTIONS-ADLER-VALUE-3): adler32_z's VALUE through NMAX's two loops (blocks 16-20), over T's
  UNMODIFIED term. The invariant is a CONGRUENCE since the last reduction (`InvV`): adler and sum2 are congruent mod 65521 to
  the spec's prefix sums at j bytes, and bounded linearly in the j − js bytes read since the last MOD. `inv_step` is one byte
  (`adler += buf[q]; sum2 += adler`); a DO16 trip is 16 applications of it, by `repeat`, through the term's nested adds. `inv_mod`
  is block 20's two urems. Block 21 (the tail, stage 4) is a premise of the outer loop, `H21`.
-/
import Brownfield.GreenAdlerV2MC

namespace Brownfield.MC
open VIRC VIRL1 VIRL2

/-- The value invariant since the last reduction: js bytes then, j bytes now. -/
def InvV (f : Int → Int) (b : Int) (a0 b0 js j : Nat) (ad s2 : BitVec 64) : Prop :=
  ad.toNat % 65521 = (a0 + sumA f b j) % 65521 ∧ s2.toNat % 65521 = (b0 + sumB a0 f b j) % 65521 ∧
    ad.toNat ≤ 65535 + 255 * (j - js) ∧ s2.toNat ≤ 65535 + 2000000 * (j - js)

/-- One byte, `adler += buf[q]; sum2 += adler`, while fewer than 7000 bytes since the last reduction. -/
theorem inv_step {f : Int → Int} {b : Int} {a0 b0 js j : Nat} {ad s2 : BitVec 64} (q : Int) (hq : q = j) (hjs : js ≤ j)
    (hm : j < js + 7000) (h : InvV f b a0 b0 js j ad s2) :
    InvV f b a0 b0 js (j + 1) (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + q))))
      (s2 + (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + q))))) := by
  subst hq
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hd : (BitVec.ofInt 8 (f (b + j))).toNat < 256 := (BitVec.ofInt 8 (f (b + j))).isLt
  have hz : (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + j)))).toNat =
      ad.toNat + (BitVec.ofInt 8 (f (b + j))).toNat := toNat_add_zext8w _ _ (by omega)
  have hs : (s2 + (ad + BitVec.setWidth 64 (BitVec.ofInt 8 (f (b + j))))).toNat =
      s2.toNat + (ad.toNat + (BitVec.ofInt 8 (f (b + j))).toNat) := by rw [toNat_add64 _ _ (by omega), hz]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = (a0 + (sumA f b j + byteN (f (b + (j : Nat))))) % 65521
    rw [hz]; unfold byteN; omega
  · show _ = (b0 + (sumB a0 f b j + (a0 + (sumA f b j + byteN (f (b + (j : Nat))))))) % 65521
    rw [hs]; unfold byteN; omega
  · rw [hz]; omega
  · rw [hs]; omega

theorem umod65521 (x : BitVec 64) : (x % 65521#64).toNat = x.toNat % 65521 := BitVec.toNat_umod

theorem umod_lt (x : BitVec 64) : (x % 65521#64).toNat < 65521 := by rw [umod65521]; omega

/-- Block 20's two urems: the invariant restarts at j. -/
theorem inv_mod {f : Int → Int} {b : Int} {a0 b0 js j : Nat} {ad s2 : BitVec 64} (h : InvV f b a0 b0 js j ad s2) :
    InvV f b a0 b0 j j (ad % 65521#64) (s2 % 65521#64) := by
  obtain ⟨h1, h2, -, -⟩ := h
  have hu := umod65521 ad
  have hv := umod65521 s2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

section
variable (b : Int) (L : Nat) (f : Int → Int)

/-- ONE DO16 trip (block 18): 16 loads at o+0 … o+15 and `buf += 16`, into block 19 with the invariant 16 bytes on. Its own
  declaration: x18 with two trips inline exceeded the default heartbeats (bf-115). -/
theorem x18body (A B a0 b0 js j : Nat) (a l rv la ad s2 : BitVec 64) (n : BitVec 32) (hjs : js ≤ j)
    (hm : j + 16 ≤ js + 5552) (hL16 : j + 16 ≤ L) (hI : InvV f b a0 b0 js j ad s2)
    (H19 : ∀ (ad' s2' : BitVec 64) (o' : Int), o' = ((j + 16 : Nat) : Int) → InvV f b a0 b0 js (j + 16) ad' s2' →
      TV b L f (packV A B) 19 a l rv ad' la s2' n o') :
    TV b L f (packV A B) 18 a l rv ad la s2 n j := by
  unfold TV; refine goA 18 rfl rfl rfl ?_; vrunV FatA_subst
  refine jA (H19 _ _ _ ?_ ?_) rfl rfl
  · show (j : Int) + 16 = ((j + 16 : Nat) : Int)
    omega
  · repeat (refine inv_step _ (by omega) (by omega) (by omega) ?_)
    exact hI

/-- NMAX's inner `do` (blocks 18, 19; exit 20 → 16), in an NMAX block that began at js bytes. `H` is the outer loop's triple at
  block 16 for this la. -/
theorem x18 (A B len : Nat) (hL : len ≤ L) (a0 b0 js : Nat) (a l rv la : BitVec 64)
    (H : ∀ (ad s2 : BitVec 64) (n : BitVec 32) (o : Int) (j : Nat), o = j → j + la.toNat = len →
      InvV f b a0 b0 j j ad s2 → ad.toNat < 65521 → s2.toNat < 65521 → TV b L f (packV A B) 16 a l rv ad la s2 n o) :
    ∀ (k : Nat) (ad s2 : BitVec 64) (n : BitVec 32) (o : Int) (j : Nat), k + 1 = n.toNat → o = j →
      j + 16 * n.toNat + la.toNat = len → j + 16 * n.toNat = js + 5552 → js ≤ j → InvV f b a0 b0 js j ad s2 →
      TV b L f (packV A B) 18 a l rv ad la s2 n o := by
  intro k
  induction k with
  | zero =>
    intro ad s2 n o j hk hoj hinv hjs hjj hI
    subst hoj
    refine x18body b L f A B a0 b0 js j a l rv la ad s2 n (by omega) (by omega) (by omega) hI
      (fun ad' s2' o' ho' hI' => ?_)
    unfold TV; refine goA 19 rfl rfl rfl ?_; vrunV FatA_subst
    refine goA 20 rfl rfl rfl ?_; vrunV FatA_subst
    exact jA (H _ _ _ _ (j + 16) ho' (by omega) (inv_mod hI') (umod_lt _) (umod_lt _)) rfl rfl
  | succ k ih =>
    intro ad s2 n o j hk hoj hinv hjs hjj hI
    subst hoj
    refine x18body b L f A B a0 b0 js j a l rv la ad s2 n (by omega) (by omega) (by omega) hI
      (fun ad' s2' o' ho' hI' => ?_)
    unfold TV; refine goA 19 rfl rfl rfl ?_; vrunV FatA_subst
    refine jA (ih _ _ _ _ (j + 16) ?_ ho' ?_ ?_ (by omega) hI') rfl rfl
    · show k + 1 = (n + 4294967295#32).toNat
      rw [toNat_dec32 n (by omega)]; omega
    · show j + 16 + 16 * (n + 4294967295#32).toNat + la.toNat = len
      rw [toNat_dec32 n (by omega)]; omega
    · show j + 16 + 16 * (n + 4294967295#32).toNat = js + 5552
      rw [toNat_dec32 n (by omega)]; omega

/-- NMAX's outer `while (len >= NMAX)` (blocks 16, 17; exit 21), with block 21's triple as a premise. At block 16 the invariant
  has just restarted (js = j), and the values are reduced unless no NMAX block has run yet (and then la ≥ 16). -/
theorem x16 (A B len : Nat) (hL : len ≤ L) (a0 b0 : Nat) (a l rv : BitVec 64)
    (H21 : ∀ (ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (j : Nat), o = j → j + la.toNat = len → la.toNat < 5552 →
      InvV f b a0 b0 j j ad s2 → (ad.toNat < 65521 ∧ s2.toNat < 65521) ∨ 16 ≤ la.toNat →
      TV b L f (packV A B) 21 a l rv ad la s2 n o) :
    ∀ (k : Nat) (ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (j : Nat), k = la.toNat → o = j → j + la.toNat = len →
      InvV f b a0 b0 j j ad s2 → (ad.toNat < 65521 ∧ s2.toNat < 65521) ∨ 16 ≤ la.toNat →
      TV b L f (packV A B) 16 a l rv ad la s2 n o := by
  have h347 : (347#32 : BitVec 32).toNat = 347 := by decide
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ad la s2 n o j hk hoj hinv hI hR
    unfold TV; refine goA 16 rfl rfl rfl ?_
    by_cases h : 5552 ≤ la.toNat
    · vrunV FatA_subst
      refine goA 17 rfl rfl rfl ?_; vrunV FatA_subst
      have hd := toNat_sub64 la 5552 (by omega) h
      refine jA (x18 b L f A B len hL a0 b0 j a l rv (la - 5552#64)
        (fun ad' s2' n' o' j' h1 h2 h3 h4 h5 =>
          ih _ (by rw [hd]; omega) ad' (la - 5552#64) s2' n' o' j' rfl h1 h2 h3 (Or.inl ⟨h4, h5⟩))
        346 _ _ _ _ j (by decide) hoj ?_ ?_ (Nat.le_refl j) hI) rfl rfl
      · show j + 16 * (347#32 : BitVec 32).toNat + (la - 5552#64).toNat = len
        omega
      · show j + 16 * (347#32 : BitVec 32).toNat = j + 5552
        omega
    · vrunV FatA_subst
      exact jA (H21 _ _ _ _ _ j hoj hinv (by omega) hI hR) rfl rfl

end

end Brownfield.MC

#print axioms Brownfield.MC.inv_step
#print axioms Brownfield.MC.x16
