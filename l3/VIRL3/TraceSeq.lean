/-
  O95 layer L3, Lean arm (STATUS-vir row 661, HIGH-3's remedy): R6's n-call bound as a statement about F's RUNS.
  `R6` (Trace.lean) bounds `emitsBy`, a count over specification functions; its statement names no `F`, no `Triple` and no
  `Step₂`. OBJECT-L3 §3.5 asks for the bound "by sequencing n instances of (3) in the LOGIC". Here:
  - the caller's write of a frame is an L2 TERM, `writeN p fr 67` (67 stores), with its own triple (`writeN_triple`);
  - `Served p s frs σ σ' k` sequences, for each frame, a ⟶₂ run of the write and then a ⟶₂ run of `closeAt p F`, and counts
    in k the calls whose ACTUAL pre-call store makes F emit for sender s;
  - `r6_seq`: k is at most s's tokens in the initial store. Its proof applies `R6_call` (hence R4, hence F) at every call.
  A router that never decrements its bucket would make the statement false: two emitting frames from one token give k = 2.
-/
import VIRL3.Trace
import VIRL2.Y5

namespace VIRL3
open VIRL1 VIRL2 Classical

/-- The caller's write of frame `fr` as an L2 term: cells p + n − 1, …, p + 0 of the region at p take `fr`'s contents. -/
def writeN (p : Int) (fr : Int → Int) : Nat → Tm₂
  | 0 => .ret (.const (.cap p))
  | n + 1 => .letOp .store [.const (.cap p), .const (.int (n : Int)), .const (.int (fr (p + n)))] tcap (writeN p fr n)

theorem writeN_subst (p : Int) (fr : Int → Int) (v : Atom₂) : ∀ (n k : Nat), (writeN p fr n).subst k v = writeN p fr n
  | 0, k => by simp [writeN, Tm.subst, Atom.subst]
  | n + 1, k => by simp [writeN, Tm.subst, Atom.substL, Atom.subst, writeN_subst p fr v n (k + 1)]

/-- The write's triple: from the region at p holding g, the region holds `fr` on [p, p + n) and g elsewhere. -/
theorem writeN_triple (p : Int) (fr : Int → Int) : ∀ (n : Nat) (g : Int → Int), n ≤ 87 →
    Triple (RegionAt p 87 g) (writeN p fr n)
      (fun v σ => v = .const (.cap p) ∧ RegionAt p 87 (fun a => if p ≤ a ∧ a < p + n then fr a else g a) σ)
  | 0, g, _ => by
    have hg : (fun a => if p ≤ a ∧ a < p + ((0 : Nat) : Int) then fr a else g a) = g := by
      funext a; rw [if_neg (by push_cast; omega)]
    rw [hg]
    exact conseq (fun σ h => ⟨rfl, h⟩) (fun _ _ h => h) (ret_rule rfl)
  | n + 1, g, hn => by
    refine letOp_rule rfl (store_at p 87 g n (fr (p + n)) ⟨by omega, by omega⟩) (fun c => pre_pure (fun hc => ?_))
    subst hc
    rw [writeN_subst]
    refine conseq (fun σ h => h) (fun v σ h => ⟨h.1, ?_⟩) (writeN_triple p fr n _ (by omega))
    have he : (fun a => if p ≤ a ∧ a < p + (n : Int) then fr a else Function.update g (p + n) (fr (p + n)) a) =
        (fun a => if p ≤ a ∧ a < p + ((n + 1 : Nat) : Int) then fr a else g a) := by
      funext a
      by_cases h1 : p ≤ a ∧ a < p + (n : Int)
      · rw [if_pos h1, if_pos (by push_cast; omega)]
      · rw [if_neg h1]
        by_cases ha : a = p + n
        · subst ha; rw [if_pos (by push_cast; omega)]; simp
        · rw [Function.update_of_ne ha, if_neg (by push_cast; omega)]
    rw [← he]; exact h.2

/-- A triple read on the WHOLE store (no frame): a run that returns ends in a well-formed store satisfying the post. -/
theorem triple_whole {P : Assn} {e : Tm₂} {Q : Atom₂ → Assn} {σ σ' : Store} {a : Atom₂} (h : Triple P e Q) (hP : P σ)
    (hwf : Store.WF σ) (hs : Steps₂ (e, σ) (.ret a, σ')) : ∃ v, a.eval = some v ∧ Store.WF σ' ∧ Q v σ' := by
  have hd : Store.Disj σ Store.empty := ⟨Finmap.Disjoint.symm _ _ (Finmap.disjoint_empty _),
    Finmap.Disjoint.symm _ _ (Finmap.disjoint_empty _)⟩
  obtain ⟨-, h2⟩ := h σ Store.empty hP hd (by rw [Store.union_empty]; exact hwf)
  obtain ⟨v, σq, hv, -, hσ', hwf', hQ⟩ := h2 a σ' (by rw [Store.union_empty]; exact hs)
  rw [Store.union_empty] at hσ'
  subst hσ'
  exact ⟨v, hv, hwf', hQ⟩

/-- A store's cells as a world (0 outside its heap). -/
def cells (σ : Store) (a : Int) : Int := (σ.H.lookup a).getD 0

theorem cells_of_regionAt {p : Int} {g : Int → Int} {σ : Store} (h : RegionAt p 87 g σ) {a : Int} (h1 : p ≤ a)
    (h2 : a < p + 87) : cells σ a = g a := by
  simp [cells, h.2 a, Store.InRegion, h1, h2]

/-- Emits and the sender read only the region's cells, once the sender and topic are in range. -/
theorem emits_congr {p : Int} {g g' : Int → Int} (hag : ∀ a, p ≤ a → a < p + 87 → g a = g' a)
    (hs0 : 0 ≤ SvA g p) (hs4 : SvA g p < 4) (ht0 : 0 ≤ TvA g p) (ht4 : TvA g p < 4) :
    (Emits g p ↔ Emits g' p) ∧ SvA g p = SvA g' p := by
  have hS : SvA g p = SvA g' p := by
    simp only [SvA]
    rw [hag (p + 7) (by omega) (by omega), hag (p + 8) (by omega) (by omega), hag (p + 9) (by omega) (by omega),
      hag (p + 10) (by omega) (by omega)]
  have hT : TvA g p = TvA g' p := by
    simp only [TvA]
    rw [hag (p + 11) (by omega) (by omega), hag (p + 12) (by omega) (by omega), hag (p + 13) (by omega) (by omega),
      hag (p + 14) (by omega) (by omega)]
  have hM : MgA g p = MgA g' p := by
    simp only [MgA]
    rw [hag (p + 3) (by omega) (by omega), hag (p + 4) (by omega) (by omega), hag (p + 5) (by omega) (by omega),
      hag (p + 6) (by omega) (by omega)]
  have h0 : g (p + 0) = g' (p + 0) := hag (p + 0) (by omega) (by omega)
  have hA : g (aclA g p) = g' (aclA g' p) := by
    have he : aclA g p = aclA g' p := by simp only [aclA, hS, hT]
    rw [← he]; exact hag _ (by simp only [aclA]; omega) (by simp only [aclA]; omega)
  have hB : g (bktA g p) = g' (bktA g' p) := by
    have he : bktA g p = bktA g' p := by simp only [bktA, hS]
    rw [← he]; exact hag _ (by simp only [bktA]; omega) (by simp only [bktA]; omega)
  refine ⟨?_, hS⟩
  unfold Emits
  rw [h0, hM, hA, hB]

/-- n calls of F, each after the caller's write of the next frame, all as ⟶₂ runs on the whole store; k counts the calls whose
    ACTUAL pre-call store makes F emit for sender s. -/
inductive Served (p s : Int) : List (Int → Int) → Store → Store → Nat → Prop
  | nil (σ : Store) : Served p s [] σ σ 0
  | cons {fr : Int → Int} {frs : List (Int → Int)} {σ σw σ₁ σ' : Store} {a b : Atom₂} {k : Nat}
      (hw : Steps₂ (writeN p fr 67, σ) (.ret a, σw)) (hc : Steps₂ (closeAt p F, σw) (.ret b, σ₁))
      (hr : Served p s frs σ₁ σ' k) :
      Served p s (fr :: frs) σ σ' ((if Emits (cells σw) p ∧ SvA (cells σw) p = s then 1 else 0) + k)

/-- **r6_seq** (OBJECT-L3 §3.5, sequenced in the logic): over any served run of in-range frames from a well-formed store that
    is exactly the region at p, the calls at which F emits for sender s are at most s's tokens in the initial store. Each call
    is `R6_call` (R4 for F) at the store the caller's write produced. -/
theorem r6_seq {p s : Int} (hs : 0 ≤ s) (hs4 : s < 4) :
    ∀ {frs : List (Int → Int)} {σ σ' : Store} {k : Nat}, Served p s frs σ σ' k →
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
    obtain ⟨-, -, hwf1, -, hreg1⟩ := triple_whole (R6_call p f fr hfr) hregw' hwfw hc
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

#print axioms VIRL3.writeN_triple
#print axioms VIRL3.r6_seq
