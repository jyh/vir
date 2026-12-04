/- Row 661 (O95, L3), the red control: FM never decrements its bucket. R4M fails (one error); `R6` keeps the standard
   axioms and `r6_seqM` takes sorryAx. EXIT=1 BY DESIGN. -/
import VIRL3.TraceSeq
/-! ## FM: F with its bucket decrement removed (`sub (.v "t") (.i 1)` becomes `.v "t"`), and R4, R6_call, Served and
    r6_seq copied for FM by counted renames. -/
namespace VIRL3
open VIRL1 VIRL2 Classical

/-- F (inputs/L3-programs.md "F"), named. -/
def FnM : NT :=
  .op "n" tint .load [.v "w", .i 0] <|
  .ite (le (.i 24) (.v "n"))
    (RD32 "w" 0 "magic" <| RD32 "w" 4 "sender" <| RD32 "w" 8 "topic" <|
      .op "a" tint .load [.v "w", add (.i A) (add (mul (.v "sender") (.i NTp)) (.v "topic"))] <|
      .op "t" tint .load [.v "w", add (.i K) (.v "sender")] <|
      .ite (conj (eq (.v "magic") (.i MAGIC)) (conj (eq (.v "a") (.i 1)) (lt (.i 0) (.v "t"))))
        (.op "w1" tcap .store [.v "w", add (.i K) (.v "sender"), .v "t"] (EMIT "w1"))
        (EXIT "w" 2))
    (EXIT "w" 1)

def FM : Tm₂ := FnM.c ["w"]

set_option linter.unusedSimpArgs false in
/-- R4M (OBJECT-L3 §3.3) for FM: from the world alone, FM returns the world, its contents `postF f p`. -/
theorem R4M {p : Int} {f : Int → Int} (hs0 : 0 ≤ SvA f p) (hs4 : SvA f p < 4) (ht0 : 0 ≤ TvA f p) (ht4 : TvA f p < 4) :
    Triple (RegionAt p 87 f) (closeAt p FM) (fun v σ => v = .const (.cap p) ∧ RegionAt p 87 (postF f p) σ) := by
  simp only [SvA, TvA] at hs0 hs4 ht0 ht4
  simp only [closeAt, FM, FnM, RD32, EXIT, EMIT, NT.c, NA.c, add, sub, mul, le, lt, eq, conj, List.map, List.idxOf,
    List.findIdx, List.findIdx.go, String.reduceAppend, String.reduceBEq, cond_true, cond_false, Nat.reduceAdd, Nat.zero_add,
    Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  ld
  by_cases hn : 24 ≤ f (p + 0)
  · have hn' : 24 ≤ f p := by simpa using hn
    refine ite_true_rule rfl (by simp [Const.toBool, Const.ofL1, hn']) ?_
    ld; ld; ld; ld; pl (MgA f p)
    ld; ld; ld; ld; pl (SvA f p)
    ld; ld; ld; ld; pl (TvA f p)
    ld; ld
    by_cases he : Emits f p
    · refine ite_true_rule rfl (by simp [Const.toBool, Const.ofL1, Emits, aclA, bktA, A, K, NW, NS, NTp, MAGIC] at he ⊢; simp [he]) ?_
      st; st; st
      refine ret_rule' rfl (fun σ h => ⟨rfl, ?_⟩)
      simpa [postF, hn', he, bktA, K, A, NW, NS, NTp] using h
    · refine ite_false_rule rfl (by simp [Const.toBool, Const.ofL1, Emits, aclA, bktA, A, K, NW, NS, NTp, MAGIC] at he ⊢; omega) ?_
      st
      refine ret_rule' rfl (fun σ h => ⟨rfl, ?_⟩)
      simpa [postF, hn', he] using h
  · have hn' : ¬ 24 ≤ f p := by simpa using hn
    refine ite_false_rule rfl (by simp [Const.toBool, Const.ofL1, hn']) ?_
    refine letOp_rule rfl (store_at _ 87 _ 1 1 (by decide)) (fun c => pre_pure (fun hc => ?_))
    subst hc; simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, Int.reduceAdd]
    exact ret_rule' rfl (fun σ h => ⟨rfl, by simpa [postF, hn'] using h⟩)

/-- Each call is an instance of R4M at the world the caller left. -/
theorem R6_callM (p : Int) (f fr : Int → Int) (h : InRange p fr) :
    Triple (RegionAt p 87 (withFrame p f fr)) (closeAt p FM)
      (fun v σ => v = .const (.cap p) ∧ RegionAt p 87 (postF (withFrame p f fr) p) σ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact R4M (by rwa [SvA_withFrame]) (by rwa [SvA_withFrame]) (by rwa [TvA_withFrame]) (by rwa [TvA_withFrame])

/-- n calls of FM, each after the caller's write of the next frame, all as ⟶₂ runs on the whole store; k counts the calls whose
    ACTUAL pre-call store makes FM emit for sender s. -/
inductive ServedM (p s : Int) : List (Int → Int) → Store → Store → Nat → Prop
  | nil (σ : Store) : ServedM p s [] σ σ 0
  | cons {fr : Int → Int} {frs : List (Int → Int)} {σ σw σ₁ σ' : Store} {a b : Atom₂} {k : Nat}
      (hw : Steps₂ (writeN p fr 67, σ) (.ret a, σw)) (hc : Steps₂ (closeAt p FM, σw) (.ret b, σ₁))
      (hr : ServedM p s frs σ₁ σ' k) :
      ServedM p s (fr :: frs) σ σ' ((if Emits (cells σw) p ∧ SvA (cells σw) p = s then 1 else 0) + k)

/-- **r6_seqM** (OBJECT-L3 §3.5, sequenced in the logic): over any served run of in-range frames from a well-formed store that
    is exactly the region at p, the calls at which FM emits for sender s are at most s's tokens in the initial store. Each call
    is `R6_callM` (R4 for FM) at the store the caller's write produced. -/
theorem r6_seqM {p s : Int} (hs : 0 ≤ s) (hs4 : s < 4) :
    ∀ {frs : List (Int → Int)} {σ σ' : Store} {k : Nat}, ServedM p s frs σ σ' k →
      ∀ (f : Int → Int), RegionAt p 87 f σ → Store.WF σ → (∀ fr ∈ frs, InRange p fr) → 0 ≤ f (p + (83 + s)) →
        (k : Int) ≤ f (p + (83 + s)) := by
  intro frs σ σ' k hS
  induction hS with
  | nil σ => intro f _ _ _ h0; simpa using h0
  | cons hw hc hr ih =>
    rename_i fr frs σ σw σ₁ σ' a b k
    intro f hreg hwf hin h0
    have hfr := hin fr (by simp)
    obtain ⟨-, -, hwfw, -, hregw⟩ := triple_whole (writeN_triple p fr 67 f (by omega)) hreg hwf hw
    have hregw' : RegionAt p 87 (withFrame p f fr) σw := by
      have : (fun a => if p ≤ a ∧ a < p + ((67 : Nat) : Int) then fr a else f a) = withFrame p f fr := by
        funext a; simp [withFrame]
      rw [← this]; exact hregw
    obtain ⟨-, -, hwf1, -, hreg1⟩ := triple_whole (R6_callM p f fr hfr) hregw' hwfw hc
    have ih' := ih (postF (withFrame p f fr) p) hreg1 hwf1 (fun x hx => hin x (by simp [hx]))
    have hb := post_bucket p s f fr hfr hs hs4
    obtain ⟨h1, h2, h3, h4⟩ := hfr
    have hcg := emits_congr (g := withFrame p f fr) (g' := cells σw) (p := p)
      (fun a ha1 ha2 => (cells_of_regionAt hregw' ha1 ha2).symm)
      (by rwa [SvA_withFrame]) (by rwa [SvA_withFrame]) (by rwa [TvA_withFrame]) (by rwa [TvA_withFrame])
    have hobs : (Emits (cells σw) p ∧ SvA (cells σw) p = s) ↔ (Emits (withFrame p f fr) p ∧ SvA (withFrame p f fr) p = s) := by
      rw [hcg.1, hcg.2]
    by_cases he : Emits (withFrame p f fr) p ∧ SvA (withFrame p f fr) p = s
    · have ht : 0 < f (p + (83 + s)) := by
        obtain ⟨⟨-, -, -, h⟩, hss⟩ := he
        have : withFrame p f fr (bktA (withFrame p f fr) p) = f (p + (83 + s)) := by
          simp only [bktA, hss]; simp [withFrame]; omega
        rw [this] at h; exact h
      rw [hb, if_pos he] at ih'
      rw [if_pos (hobs.mpr he)]; push_cast; have := ih' (by omega); omega
    · rw [hb, if_neg he] at ih'
      rw [if_neg (fun h => he (hobs.mp h))]; push_cast; have := ih' h0; omega

end VIRL3

#print axioms VIRL3.R6
#print axioms VIRL3.R4M
#print axioms VIRL3.r6_seqM
