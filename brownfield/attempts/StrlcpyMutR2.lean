/-
  STATUS-vir row 537 stage 2 (PREDICTIONS-STRLCPY-TRIPLE-2): strlcpy's blocks 8–15 and the claim. Discharges stage 1's premise
  `H8T` (GreenStrlcpy1, unchanged) and composes `strlcpy_safe` on the price note's three hypotheses. The scan (12, 13, 14) runs
  by strong induction on hnul's witness minus the offset; block 15's `sub nsw` is the one op fact (`subNsw64`).
-/
import Brownfield.GreenStrlcpy1

namespace Brownfield.SL
open VIRC VIRL1 VIRL2

/-- `sub nsw i64 x, 1` answers when 1 ≤ x < 2^63 (no fault). -/
theorem subNsw64 {a : Int} (h1 : 1 ≤ a) (h2 : a < 9223372036854775808) :
    (MOp.chk .subNsw .w64).apply [.bits .w64 (BitVec.ofInt 64 a), .bits .w64 (BitVec.ofNat 64 1)]
      = some (.bits .w64 (BitVec.ofInt 64 a - BitVec.ofNat 64 1)) := by
  have h1' : (BitVec.ofNat 64 1).toInt = 1 := by decide
  have hf : VIRL2.fitsS 64 ((BitVec.ofInt 64 a).toInt - (BitVec.ofNat 64 1).toInt) = true := by
    rw [toInt64 (by omega) h2, h1']; simp only [VIRL2.fitsS, decide_eq_true_eq]; omega
  show (if VIRL2.fitsS 64 ((BitVec.ofInt 64 a).toInt - (BitVec.ofNat 64 1).toInt) = true
      then some (BitVec.ofInt 64 a - BitVec.ofNat 64 1) else none).bind (fun r => some (Const.bits .w64 r)) = _
  rw [if_pos hf]
  rfl

/-- The scan's test, `icmp ne i8` read through `not (eq …)`. -/
theorem not_dec_true {p : Prop} [Decidable p] (h : (!decide p) = true) : ¬p := fun hp => by simp [hp] at h

/-- The post: dst's region, whatever it now holds. -/
theorem post_ex {P : Assn} {d : Int} {Ld : Nat} {g : Int → Int} {σ : Store} (h : (P ∗ RegionAt d Ld g) σ) :
    (P ∗ (fun σ => ∃ g, RegionAt d Ld g σ)) σ := by
  obtain ⟨σ₁, σ₂, hd, he, h1, h2⟩ := h
  exact ⟨σ₁, σ₂, hd, he, h1, g, h2⟩

theorem goR {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatS)) = some (.const (.int 15)))
    (h : Triple P (((raiseT slRet).subst 0 v).subst 0 FatS) Q) : Triple P (.app FatS a) Q := by
  rw [← sl_default] at h
  exact enter_default 15 sl_chain ha hv rfl h

section
variable (s d : Int) (Ls Ld : Nat) (fs : Int → Int)

/-- Block 15: `ofInt 64 (o − 0)`, then `sub nsw … 1`, which fits since 1 ≤ o ≤ Ls < 2^63, then `ret` into PostS. -/
theorem y15 (hLs : Ls < 2 ^ 63) (ds da nl : BitVec 64) (o o2 : Int) (g : Int → Int) (h1 : 1 ≤ o) (h2 : o ≤ Ls) :
    TS s d Ls Ld fs 15 ds da nl 0 o o2 g := by
  unfold TS; refine goR rfl rfl ?_; unfold slRet; vrunV FatS_subst
  refine mopR (c := .bits .w64 (BitVec.ofInt 64 (o - 0) - BitVec.ofNat 64 1)) rfl ?_ ?_
  · rw [constsOf_two, Option.bind_some]; exact subNsw64 (by omega) (by omega)
  vnorm FatS_subst
  exact ret_rule' rfl (fun _ h => post_ex h)

/-- SB2: the scan (blocks 12, 13, 14) by strong induction on k0 − o, k0 hnul's witness: 0 ≤ o and no zero in src[0, o). -/
theorem y12 (hLs : Ls < 2 ^ 63) (k0 : Int) (hk0 : 0 ≤ k0) (hkL : k0 < (Ls : Int)) (hkz : BitVec.ofInt 8 (fs (s + k0)) = 0)
    (ds da nl : BitVec 64) (o2 : Int) :
    ∀ (m : Nat) (o : Int) (g : Int → Int), m = (k0 - o).toNat → 0 ≤ o → NoZ s fs o →
      TS s d Ls Ld fs 12 ds da nl 0 o o2 g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro o g hm ho hz
    have hoLs : o < Ls := noz_lt ⟨k0, hk0, hkL, hkz⟩ hz
    unfold TS; refine goS 12 rfl rfl rfl ?_; vrunV FatS_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
    · have hb : BitVec.ofInt 8 (fs (s + o)) ≠ 0 := not_dec_true hc
      have hok : o < k0 := by
        by_cases h : o < k0
        · exact h
        · exfalso
          by_cases h' : o = k0
          · subst h'; exact hb hkz
          · exact hz k0 hk0 (by omega) hkz
      refine goS 13 rfl rfl rfl ?_; vrunV FatS_subst
      refine jS (ih _ ?_ _ _ rfl (by omega) (noz_succ hz hb)) rfl rfl
      omega
    · refine goS 14 rfl rfl rfl ?_; vrunV FatS_subst
      exact jS (y15 s d Ls Ld fs hLs _ _ _ _ _ _ (by omega) (by omega)) rfl rfl

/-- `H8T`: block 8 on stage 1's hand-off. nleft ≠ 0 goes to 15. nleft = 0 goes to 9, then the NUL store at o_dst = dsize − 1
  (block 10) unless dsize = 0, then 11 and the scan. -/
theorem y8 (ds : BitVec 64) (hLs : Ls < 2 ^ 63) (hdsL : ds.toNat ≤ Ld)
    (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0) : H8T s d Ls Ld fs ds := by
  intro nl o g hA
  obtain ⟨k0, hk0, hkL, hkz⟩ := hnul
  unfold TS; refine goS 8 rfl rfl rfl ?_
  rcases hA with ⟨hn, ho, hod, hz⟩ | ⟨hn, h1, h2⟩
  · vrunV FatS_subst
    refine goS 9 rfl rfl rfl ?_
    rcases hod with hod | ⟨ho0, hd0⟩
    · vrunV FatS_subst
      clear hdsL
      refine goS 10 rfl rfl rfl ?_; vrunV FatS_subst
      refine goS 11 rfl rfl rfl ?_; vrunV FatS_subst
      exact jS (y12 s d Ls Ld fs hLs k0 hk0 hkL hkz _ _ _ _ _ _ _ rfl ho hz) rfl rfl
    · vrunV FatS_subst
      refine goS 11 rfl rfl rfl ?_; vrunV FatS_subst
      exact jS (y12 s d Ls Ld fs hLs k0 hk0 hkL hkz _ _ _ _ _ _ _ rfl ho hz) rfl rfl
  · vrunV FatS_subst
    exact jS (y15 s d Ls Ld fs hLs _ _ _ _ _ _ h1 h2) rfl rfl

end

theorem ofInt_le {dsize : Int} {Ld : Nat} (hds : 0 ≤ dsize ∧ dsize ≤ Ld) : (BitVec.ofInt 64 dsize).toNat ≤ Ld := by
  have hlt := (BitVec.ofInt 64 dsize).isLt
  by_cases hbig : dsize < 2 ^ 64
  · rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hds.1 (by exact_mod_cast hbig)]; omega
  · omega

/-- strlcpy is memory-safe at L2 over T's `--movechk` term: from src's region (Ls < 2^63 cells holding a zero byte, in the term's
  own reading) and dst's (at least dsize cells), no run faults, every stored src and dst pointer stays in its region (one past the
  end included), and every finishing run leaves src unchanged and dst holding something. -/
theorem strlcpy_safe (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (hds : 0 ≤ dsize ∧ dsize ≤ Ld) (hLs : Ls < 2 ^ 63)
    (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0) :
    Triple (RegionAt s Ls fs ∗ RegionAt d Ld fd) (eStrlcpy d s dsize) (PostS s d Ls Ld fs) :=
  strlcpy_of_b8 d s dsize Ls Ld fs fd hds hnul (y8 s d Ls Ld fs _ hLs (ofInt_le hds) hnul)

end Brownfield.SL

#print axioms Brownfield.SL.y12
#print axioms Brownfield.SL.y8
#print axioms Brownfield.SL.strlcpy_safe
