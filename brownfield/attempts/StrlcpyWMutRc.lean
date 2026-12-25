/-
  STATUS-vir row 540 stage V2 (PREDICTIONS-STRLCPY-VALUE-2): strlcpy's blocks 8–15 with the VALUE, and the claim `strlcpy_value`.
  Discharges V1's premise `H8V` (GreenStrlcpyV1, unchanged) with the result `ofInt 64 L` and dst `cpy`: n = min(D − 1, L) bytes
  copied and a NUL at n when D ≠ 0, D being the term's own reading of dsize (size_t, `(ofInt 64 dsize).toNat`).
-/
import Brownfield.GreenStrlcpyV1

namespace Brownfield.SL
open VIRC VIRL1 VIRL2

/-- dst after strlcpy: n = min(D − 1, L) bytes of src and a NUL at n when D ≠ 0; fd when D = 0. -/
def cpy (d s D L : Int) (fs fd : Int → Int) : Int → Int :=
  if D = 0 then fd else Function.update (cpyAt d s fs fd (min (D - 1) L)) (d + min (D - 1) L) 0

/-- The count's exit: o + 1 = D bytes … the NUL store at o completes cpy (n = o since o ≤ L). -/
theorem cpy_count (d s D L o : Int) (fs fd : Int → Int) (h0 : 0 ≤ o) (h1 : o + 1 = D) (h2 : o ≤ L) :
    Function.update (cpyAt d s fs fd o) (d + o) 0 = cpy d s D L fs fd := by
  have hm : min (D - 1) L = o := by omega
  unfold cpy; rw [if_neg (by omega), hm]

/-- The copied-zero exit: the zero at L was copied, so cpyAt (L + 1) is already cpy (n = L). -/
theorem cpy_break (d s D L : Int) (fs fd : Int → Int) (hL0 : 0 ≤ L) (h1 : L + 1 < D)
    (hz : BitVec.ofInt 8 (fs (s + L)) = 0) : cpyAt d s fs fd (L + 1) = cpy d s D L fs fd := by
  have hm : min (D - 1) L = L := by omega
  have h0 : ((BitVec.ofInt 8 (fs (s + L))).toNat : Int) = 0 := by simp [hz]
  unfold cpy; rw [if_neg (by omega), hm, ← cpyAt_succ d s fs fd L hL0, h0]

theorem cpy_empty (d s D L : Int) (fs fd : Int → Int) (h : D = 0) : cpy d s D L fs fd = fd := by
  unfold cpy; rw [if_pos h]

/-- The return: `ofInt 64 (L + 1 − 0) − 1` is L. -/
theorem ret_val (L : Int) : BitVec.ofInt 64 (L + 1 - 0) - BitVec.ofNat 64 1 = BitVec.ofInt 64 L := by
  have h1 : L + 1 - 0 = L + 1 := by omega
  have h2 : BitVec.ofInt 64 1 = BitVec.ofNat 64 1 := by decide
  rw [h1, BitVec.ofInt_add, h2, BitVec.add_sub_cancel]

/-- The scan's zero arm, `icmp ne i8` read through `not (eq …)`. -/
theorem not_dec_false {p : Prop} [Decidable p] (h : (!decide p) = false) : p := by
  by_cases hp : p
  · exact hp
  · simp [hp] at h

section
variable (s d : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int)

/-- Block 15 at o = L + 1 with dst final: the result is L. -/
theorem y15V (h : Int → Int) (hLs : Ls < 2 ^ 63) (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (ds da nl : BitVec 64) (o o2 : Int)
    (g : Int → Int) (ho : o = L + 1) (hg : g = h) : TV s d Ls Ld fs (BitVec.ofInt 64 L) h 15 ds da nl 0 o o2 g := by
  subst ho hg
  unfold TV; refine goR rfl rfl ?_; unfold slRet; vrunV FatS_subst
  refine mopR (c := .bits .w64 (BitVec.ofInt 64 (L + 1 - 0) - BitVec.ofNat 64 1)) rfl ?_ ?_
  · rw [constsOf_two, Option.bind_some]; exact subNsw64 (by omega) (by omega)
  vnorm FatS_subst
  exact ret_rule' rfl (fun _ hσ => ⟨by
    show (.const (.bits .w64 (BitVec.ofInt 64 (L + 1 - 0) - BitVec.ofNat 64 1)) : Atom₂) = (.const (.bits .w64 (BitVec.ofInt 64 L)) : Atom₂)
    rw [ret_val], hσ⟩)

/-- SW4: the scan with dst final, by strong induction on L − o; it stops exactly at L. -/
theorem y12V (h : Int → Int) (hLs : Ls < 2 ^ 63) (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0)
    (hLn : NoZ s fs L) (ds da nl : BitVec 64) (o2 : Int) :
    ∀ (m : Nat) (o : Int) (g : Int → Int), m = (L - o).toNat → 0 ≤ o → NoZ s fs o → g = h →
      TV s d Ls Ld fs (BitVec.ofInt 64 L) h 12 ds da nl 0 o o2 g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro o g hm ho hz hg
    have hoLs : o < Ls := noz_lt ⟨L, hL0, hLL, hLz⟩ hz
    unfold TV; refine goS 12 rfl rfl rfl ?_; vrunV FatS_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · have hb : BitVec.ofInt 8 (fs (s + o)) ≠ 0 := not_dec_true hc
      have hok : o < L := by
        by_cases h1 : o < L
        · exact h1
        · exfalso
          by_cases h2 : o = L
          · subst h2; exact hb hLz
          · exact hz L hL0 (by omega) hLz
      refine goS 13 rfl rfl rfl ?_; vrunV FatS_subst
      refine jS (ih _ ?_ _ _ rfl (by omega) (noz_succ hz hb) hg) rfl rfl
      omega
    · have hb0 : BitVec.ofInt 8 (fs (s + o)) = 0 := not_dec_false hc
      clear hLn
      have hoL : o = L := by
        by_cases h1 : o < L
        · exact absurd hb0 (hLn o ho h1)
        · by_cases h2 : L < o
          · exact absurd hLz (hz L hL0 h2)
          · omega
      refine goS 14 rfl rfl rfl ?_; vrunV FatS_subst
      exact jS (y15V s d Ls Ld fs L h hLs hL0 hLL _ _ _ _ _ _ (by omega) hg) rfl rfl

/-- `H8V` with the result L and dst `cpy`: the copied zero goes to 15; the count's end stores the NUL (or not, D = 0) and scans. -/
theorem y8V (ds : BitVec 64) (hLs : Ls < 2 ^ 63) (hdsL : ds.toNat ≤ Ld) (hL0 : 0 ≤ L) (hLL : L < (Ls : Int))
    (hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L) :
    H8V s d Ls Ld fs fd L (BitVec.ofInt 64 L) (cpy d s ds.toNat L fs fd) ds := by
  intro nl o g hA
  unfold TV; refine goS 8 rfl rfl rfl ?_
  rcases hA with ⟨hn, ho, hod, hz, hg⟩ | ⟨hn, ho, hLd, hg⟩
  · have hoL : o ≤ L := by
      by_cases h' : L < o
      · exact absurd hLz (hz L hL0 h')
      · omega
    vrunV FatS_subst
    refine goS 9 rfl rfl rfl ?_
    rcases hod with hod | ⟨ho0, hd0⟩
    · vrunV FatS_subst
      refine goS 10 rfl rfl rfl ?_; vrunV FatS_subst
      refine goS 11 rfl rfl rfl ?_; vrunV FatS_subst
      refine jS (y12V s d Ls Ld fs L _ hLs hL0 hLL hLz hLn _ _ _ _ _ _ _ rfl ho hz ?_) rfl rfl
      rw [hg]; exact cpy_count d s _ L o fs fd ho hod hoL
    · vrunV FatS_subst
      refine goS 11 rfl rfl rfl ?_; vrunV FatS_subst
      refine jS (y12V s d Ls Ld fs L _ hLs hL0 hLL hLz hLn _ _ _ _ _ _ _ rfl ho hz ?_) rfl rfl
      rw [hg, ho0, cpyAt_zero, cpy_empty d s _ L fs fd (by omega)]
  · vrunV FatS_subst
    exact jS (y15V s d Ls Ld fs L _ hLs hL0 hLL _ _ _ _ _ _ ho (hg.trans (cpy_break d s _ L fs fd hL0 hLd hLz))) rfl rfl

end

/-- strlcpy's VALUE at L2 over T's `--movechk` term: with L src's string length (the least zero, in the term's byte reading),
  every finishing run returns L, leaves src unchanged, and leaves dst holding min(D − 1, L) bytes of src and a NUL after them when
  D ≠ 0 (D = dsize as size_t), fd elsewhere; and no run faults. -/
theorem strlcpy_value (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int) (hds : 0 ≤ dsize ∧ dsize ≤ Ld)
    (hLs : Ls < 2 ^ 63) (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L) :
    Triple (RegionAt s Ls fs ∗ RegionAt d Ld fd) (eStrlcpy d s dsize)
      (PostV s d Ls Ld fs (BitVec.ofInt 64 L) (cpy d s (BitVec.ofInt 64 dsize).toNat L fs fd)) :=
  strlcpy_v1 d s dsize Ls Ld fs fd L _ _ hds hL0 hLL hLz hLn
    (y8V s d Ls Ld fs fd L (BitVec.ofInt 64 dsize) hLs (ofInt_le hds) hL0 hLL hLz hLn)

end Brownfield.SL

#print axioms Brownfield.SL.y12V
#print axioms Brownfield.SL.y8V
#print axioms Brownfield.SL.strlcpy_value
