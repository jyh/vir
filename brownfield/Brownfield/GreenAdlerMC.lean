/-
  STATUS-vir row 530 (PREDICTIONS-ADLER-TRIPLE): zlib adler32_z's memory-safety triple at L2, on the block stepper (Stepper.lean),
  over T's UNMODIFIED term (TL_adler.lean, generated). Built bottom-up, one lemma per block entry. Every VALUE slot (adler, sum2,
  retval) is universally quantified, so safety is value-free: a branch on a value splits (`ite_both`) and both arms are proved.
  Only the length slot, the offset and n carry facts.
-/
import Brownfield.Stepper
import Brownfield.TL_adler_mc

namespace Brownfield.MC
open VIRC VIRL1 VIRL2

def DlA : Tm₂ := raiseT tl_adler_mc_body
def FatA : Atom₂ := .fix tunit tunit DlA

/-- AD1: T's dispatcher for adler32_z is a `chain` of 30 tested blocks and a default (kernel-checked, every tag). -/
theorem ad_chain : tl_adler_mc_body = chain 0 (splitN 64 tl_adler_mc_body).1 (splitN 64 tl_adler_mc_body).2 := rfl
example : (splitN 64 tl_adler_mc_body).1.length = 30 := rfl

/-- Block 30, `return`, is the chain's default: `ret` of the retval slot. -/
def adRet : Code := .ret (.fst (.snd (.snd (.snd (.var 0)))))
theorem ad_default : (splitN 64 tl_adler_mc_body).2 = adRet := rfl

theorem FatA_subst (k : Nat) (v : Atom₂) : Atom.subst FatA k v = FatA :=
  Atom.subst_wfB FatA v (n := 0) rfl (Nat.zero_le k)

def bv (x : BitVec 64) : Atom₂ := .const (.bits .w64 x)

/-- T's state: the tag, then [adler, len, retval, adler.addr, len.addr, sum2, n, buf.addr's offset, buf's capability]. -/
def sA (k : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o b : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv a) (.pair (bv l) (.pair (bv rv) (.pair (bv ad) (.pair (bv la) (.pair (bv s2)
    (.pair (.const (.bits .w32 n)) (.pair (.const (.int o)) (.pair (.const (.cap b)) (.const (.int 0)))))))))))

/-- Safety: no fault (the Triple's first half), and the region unchanged, whatever the result. -/
def PostA (b : Int) (L : Nat) (f : Int → Int) : Atom₂ → Assn := fun _ => RegionAt b L f

/-- The triple from block k's entry. -/
def TA (b : Int) (L : Nat) (f : Int → Int) (k : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : Prop :=
  Triple (RegionAt b L f) (.app FatA (sA k a l rv ad la s2 n o b)) (PostA b L f)

theorem goA {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatA)) = some (.const (.int t)))
    (hb : (splitN 64 tl_adler_mc_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatA) Q) : Triple P (.app FatA a) Q :=
  enter t ad_chain ha hv hb h

theorem goR {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatA)) = some (.const (.int 30)))
    (h : Triple P (((raiseT adRet).subst 0 v).subst 0 FatA) Q) : Triple P (.app FatA a) Q := by
  rw [← ad_default] at h
  exact enter_default 30 ad_chain ha hv rfl h

theorem jA {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatA a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatA a) Q :=
  jump_congr h ha ha'

section
variable (b : Int) (L : Nat) (f : Int → Int)

theorem b30 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 30 a l rv ad la s2 n o := by
  unfold TA; refine goR rfl rfl ?_; vnorm FatA_subst
  exact ret_rule' rfl (fun _ h => h)

theorem b29 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 29 a l rv ad la s2 n o := by
  unfold TA; refine goA 29 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b30 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b28 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 28 a l rv ad la s2 n o := by
  unfold TA; refine goA 28 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b29 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b14 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 14 a l rv ad la s2 n o := by
  unfold TA; refine goA 14 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b30 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b13 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 13 a l rv ad la s2 n o := by
  unfold TA; refine goA 13 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b14 b L f _ _ _ _ _ _ _ _) rfl rfl

/-- A VALUE branch (`65521 ≤ adler`): both arms. -/
theorem b12 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 12 a l rv ad la s2 n o := by
  unfold TA; refine goA 12 rfl rfl rfl ?_; vrun FatA_subst
  · exact jA (b13 b L f _ _ _ _ _ _ _ _) rfl rfl
  · exact jA (b14 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b5 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 5 a l rv ad la s2 n o := by
  unfold TA; refine goA 5 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b30 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b4 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 4 a l rv ad la s2 n o := by
  unfold TA; refine goA 4 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b5 b L f _ _ _ _ _ _ _ _) rfl rfl

/-- A VALUE branch (`65521 ≤ sum2`): both arms. -/
theorem b3 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 3 a l rv ad la s2 n o := by
  unfold TA; refine goA 3 rfl rfl rfl ?_; vrun FatA_subst
  · exact jA (b4 b L f _ _ _ _ _ _ _ _) rfl rfl
  · exact jA (b5 b L f _ _ _ _ _ _ _ _) rfl rfl

theorem b2 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : TA b L f 2 a l rv ad la s2 n o := by
  unfold TA; refine goA 2 rfl rfl rfl ?_; vrun FatA_subst
  exact jA (b3 b L f _ _ _ _ _ _ _ _) rfl rfl

/-- The `len == 1` path's one load, buf[o + 0], then a VALUE branch (`65521 ≤ adler`). -/
theorem b1 (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (ho : 0 ≤ o) (hoL : o < L) :
    TA b L f 1 a l rv ad la s2 n o := by
  unfold TA; refine goA 1 rfl rfl rfl ?_; vrun FatA_subst
  · exact jA (b2 b L f _ _ _ _ _ _ _ _) rfl rfl
  · exact jA (b3 b L f _ _ _ _ _ _ _ _) rfl rfl

/-! The loops. Each invariant is linear in the offset o, the remaining length la (`toNat`) and n, and carries F1's `0 ≤ o` with
  `o + … = len ≤ L` (so `o ≤ len`). adler and sum2 stay universally quantified. -/

/-- The tail's `while (len--)` (blocks 26, 27): o + la = len. -/
theorem b26 (len : Int) (hL : len ≤ L) (a l rv : BitVec 64) (n : BitVec 32) :
    ∀ (k : Nat) (ad la s2 : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TA b L f 26 a l rv ad la s2 n o := by
  intro k
  induction k with
  | zero =>
    intro ad la s2 o hk ho hinv
    unfold TA; refine goA 26 rfl rfl rfl ?_; vrun FatA_subst
    exact jA (b28 b L f _ _ _ _ _ _ _ _) rfl rfl
  | succ k ih =>
    intro ad la s2 o hk ho hinv
    unfold TA; refine goA 26 rfl rfl rfl ?_; vrun FatA_subst
    refine goA 27 rfl rfl rfl ?_; vrun FatA_subst
    refine jA (ih _ _ _ _ ?_ (by omega) ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · show o + 1 + ((la + 18446744073709551615#64).toNat : Int) = len
      rw [toNat_dec64 la (by omega)]; omega

/-- The short path's `while (len--)` (blocks 10, 11): o + la = len. -/
theorem b10 (len : Int) (hL : len ≤ L) (a l rv : BitVec 64) (n : BitVec 32) :
    ∀ (k : Nat) (ad la s2 : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TA b L f 10 a l rv ad la s2 n o := by
  intro k
  induction k with
  | zero =>
    intro ad la s2 o hk ho hinv
    unfold TA; refine goA 10 rfl rfl rfl ?_; vrun FatA_subst
    exact jA (b12 b L f _ _ _ _ _ _ _ _) rfl rfl
  | succ k ih =>
    intro ad la s2 o hk ho hinv
    unfold TA; refine goA 10 rfl rfl rfl ?_; vrun FatA_subst
    refine goA 11 rfl rfl rfl ?_; vrun FatA_subst
    refine jA (ih _ _ _ _ ?_ (by omega) ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · show o + 1 + ((la + 18446744073709551615#64).toNat : Int) = len
      rw [toNat_dec64 la (by omega)]; omega

/-- The tail's `while (len >= 16)` (blocks 23, 24, 16 loads a trip; exit 25 → 26): o + la = len. -/
theorem b23 (len : Int) (hL : len ≤ L) (a l rv : BitVec 64) (n : BitVec 32) :
    ∀ (k : Nat) (ad la s2 : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TA b L f 23 a l rv ad la s2 n o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ad la s2 o hk ho hinv
    unfold TA; refine goA 23 rfl rfl rfl ?_
    by_cases h16 : 16 ≤ la.toNat
    · vrun FatA_subst
      refine goA 24 rfl rfl rfl ?_; vrun FatA_subst
      refine jA (ih _ ?_ _ _ _ _ rfl (by omega) ?_) rfl rfl
      · show (la - 16#64).toNat < k
        rw [toNat_sub64 la 16 (by omega) h16]; omega
      · show o + 16 + ((la - 16#64).toNat : Int) = len
        rw [toNat_sub64 la 16 (by omega) h16]; omega
    · vrun FatA_subst
      refine goA 25 rfl rfl rfl ?_; vrun FatA_subst
      exact jA (b26 b L f len hL _ _ _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

/-- `if (len)` before the tail (blocks 21, 22). -/
theorem b21 (len : Int) (hL : len ≤ L) (a l rv : BitVec 64) (n : BitVec 32) (ad la s2 : BitVec 64) (o : Int)
    (ho : 0 ≤ o) (hinv : o + la.toNat = len) : TA b L f 21 a l rv ad la s2 n o := by
  unfold TA; refine goA 21 rfl rfl rfl ?_
  by_cases h0 : la.toNat = 0
  · vrun FatA_subst
    exact jA (b29 b L f _ _ _ _ _ _ _ _) rfl rfl
  · vrun FatA_subst
    refine goA 22 rfl rfl rfl ?_; vrun FatA_subst
    exact jA (b23 b L f len hL _ _ _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

/-- ONE trip of block 18 (16 loads and `buf += 16`, now with its probe), into block 19 at o + 16. Its own declaration (row 536,
  bf-125): with the probe, b18's two trips inline exceeded the default heartbeats, as V3's x18 did (bf-115). -/
theorem b18body (a l rv la ad s2 : BitVec 64) (n : BitVec 32) (o : Int) (ho : 0 ≤ o) (hoL : o + 16 ≤ L)
    (H19 : ∀ (ad' s2' : BitVec 64) (o' : Int), o' = o + 16 → TA b L f 19 a l rv ad' la s2' n o') :
    TA b L f 18 a l rv ad la s2 n o := by
  unfold TA; refine goA 18 rfl rfl rfl ?_; vrun FatA_subst
  refine jA (H19 _ _ _ ?_) rfl rfl
  omega

/-- NMAX's inner `do` (blocks 18, 19, 16 loads a trip; exit 20 → 16): o + 16·n + la = len, with n ≥ 1 at entry. `H` is the
  outer loop's triple at block 16 for this la. -/
theorem b18 (len : Int) (hL : len ≤ L) (a l rv la : BitVec 64)
    (H : ∀ (ad s2 : BitVec 64) (n : BitVec 32) (o : Int), 0 ≤ o → o + la.toNat = len → TA b L f 16 a l rv ad la s2 n o) :
    ∀ (k : Nat) (ad s2 : BitVec 64) (n : BitVec 32) (o : Int), k + 1 = n.toNat → 0 ≤ o →
      o + 16 * n.toNat + la.toNat = len → TA b L f 18 a l rv ad la s2 n o := by
  intro k
  induction k with
  | zero =>
    intro ad s2 n o hk ho hinv
    refine b18body b L f a l rv la ad s2 n o ho (by omega) (fun _ _ o' ho' => ?_)
    subst ho'
    unfold TA; refine goA 19 rfl rfl rfl ?_; vrun FatA_subst
    refine goA 20 rfl rfl rfl ?_; vrun FatA_subst
    exact jA (H _ _ _ _ (by omega) (by omega)) rfl rfl
  | succ k ih =>
    intro ad s2 n o hk ho hinv
    refine b18body b L f a l rv la ad s2 n o ho (by omega) (fun _ _ o' ho' => ?_)
    subst ho'
    unfold TA; refine goA 19 rfl rfl rfl ?_; vrun FatA_subst
    refine jA (ih _ _ _ _ ?_ (by omega) ?_) rfl rfl
    · show k + 1 = (n + 4294967295#32).toNat
      rw [toNat_dec32 n (by omega)]; omega
    · show o + 16 + 16 * ((n + 4294967295#32).toNat : Int) + (la.toNat : Int) = len
      rw [toNat_dec32 n (by omega)]; omega

/-- NMAX's outer `while (len >= NMAX)` (blocks 16, 17; exit 21): o + la = len. -/
theorem b16 (len : Int) (hL : len ≤ L) (a l rv : BitVec 64) :
    ∀ (k : Nat) (ad la s2 : BitVec 64) (n : BitVec 32) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      TA b L f 16 a l rv ad la s2 n o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ad la s2 n o hk ho hinv
    unfold TA; refine goA 16 rfl rfl rfl ?_
    by_cases h : 5552 ≤ la.toNat
    · vrun FatA_subst
      refine goA 17 rfl rfl rfl ?_; vrun FatA_subst
      have hd := toNat_sub64 la 5552 (by omega) h
      have h347 : (347#32 : BitVec 32).toNat = 347 := by decide
      refine jA (b18 b L f len hL a l rv (la - 5552#64)
        (fun ad' s2' n' o' h1 h2 => ih _ (by rw [hd]; omega) ad' (la - 5552#64) s2' n' o' rfl h1 h2)
        346 _ _ _ _ (by decide) (by omega) ?_) rfl rfl
      show o + 16 * ((347#32 : BitVec 32).toNat : Int) + ((la - 5552#64).toNat : Int) = len
      rw [h347, hd]; omega
    · vrun FatA_subst
      exact jA (b21 b L f len hL _ _ _ _ _ _ _ _ ho hinv) rfl rfl

/-- Block 0, then `len == 1` (block 1), or the folded null test (6) and `len < 16` (8): the short loop (9 → 10) or NMAX (15 → 16). -/
theorem b0 (len : Int) (hL : len ≤ L) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int)
    (hl : (l.toNat : Int) = len) : TA b L f 0 a l rv ad la s2 n o := by
  unfold TA; refine goA 0 rfl rfl rfl ?_
  by_cases h1 : l.toNat = 1
  · vrun FatA_subst
    exact jA (b1 b L f _ _ _ _ _ _ _ _ (by omega) (by omega)) rfl rfl
  · vrun FatA_subst
    refine goA 6 rfl rfl rfl ?_; vrun FatA_subst
    refine goA 8 rfl rfl rfl ?_
    by_cases h16 : l.toNat < 16
    · vrun FatA_subst
      refine goA 9 rfl rfl rfl ?_; vrun FatA_subst
      exact jA (b10 b L f len hL _ _ _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl
    · vrun FatA_subst
      refine goA 15 rfl rfl rfl ?_; vrun FatA_subst
      exact jA (b16 b L f len hL _ _ _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

end

/-- The lifted program: T's term for `adler32_z(adler, buf, len)`, with buf's capability at b. -/
def eAdler (adler b len : Int) : Tm₂ := raiseT (tl_adler_mc adler b len)

/-- The entry with the dispatcher's fix atom FOLDED as `FatA`, so no substitution ever walks its body (GreenP's whnf trap). -/
theorem eAdler_eq (adler b len : Int) : eAdler adler b len =
    .letOp (.m (.ofInt .w64)) [.const (.int adler)] tunit (.letOp (.m (.ofInt .w64)) [.const (.int len)] tunit
      (.app FatA (.pair (.const (.int 0)) (.pair (.var 1) (.pair (.var 0) (.pair (bv 0) (.pair (bv 0) (.pair (bv 0)
        (.pair (bv 0) (.pair (.const (.bits .w32 0)) (.pair (.const (.int 0)) (.pair (.const (.cap b))
          (.const (.int 0)))))))))))))) := rfl

/-- adler32_z is memory-safe at L2 for EVERY adler and every cell contents f: from a region of L ≥ len cells at buf, no run
  faults, and every finishing run leaves the region unchanged. C2's assumption (`%14 at if.end11:45`, buf ≠ null) is carried by
  the precondition, which gives buf a capability. -/
theorem adler_safe (adler b len : Int) (L : Nat) (f : Int → Int) (hlen : 0 ≤ len ∧ len < 2 ^ 64) (hL : len ≤ L) :
    Triple (RegionAt b L f) (eAdler adler b len) (PostA b L f) := by
  have hl : ((BitVec.ofInt 64 len).toNat : Int) = len := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hlen.1 (by exact_mod_cast hlen.2), Int.toNat_of_nonneg hlen.1]
  rw [eAdler_eq]
  vrun FatA_subst
  exact jA (b0 b L f len hL _ _ _ _ _ _ _ _ hl) rfl rfl

end Brownfield.MC

#print axioms Brownfield.MC.b16
#print axioms Brownfield.MC.adler_safe
