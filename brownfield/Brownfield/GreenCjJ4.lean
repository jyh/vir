/-
  row 1049 S4 (PREDICTIONS-CJSON-S4): THE CLAIM of GreenCjJ.lean, `CjClaim`, for cJSON_Minify v1.7.10 over T's hardened term, and its total form.
  - `all`: the four headers' statements at every text, by one induction on the text's length; each way the text can begin is one lemma of GreenCjJ2 (the inner loops) or GreenCjJ3 (the outer one).
  - `cj_claim`: from the buffer of any closed text, no run of the term faults, and a run that returns gives 0 and leaves the SPEC's buffer.
  - `cj_total`: and it returns. `totalise` (TotalOf.lean, row 991) makes it from the proof of `cj_claim`; the kernel checks it.
  - `cj_runs`: the same as a sentence about runs, with no triple in it; `cj_D3`: at `{"a" : 1}`, with no premise left.
  DECLARED (--void-ret): the term returns 0 where the C returns nothing.
-/
import Brownfield.GreenCjJ3
import Brownfield.TotalOf
import Brownfield.S2B.StoreUnion

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.CJM (Md mini minify region)
open Brownfield.TH (TripleH)

/-! ## The induction -/

/-- Where the text is not closed the statement asks for nothing. -/
theorem at_none {p : Int} {s out : List Nat} {n : Nat} {m : Md} {t : List Nat} (hn : mini t m = none) : At p s out n m t := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  rw [hn] at hm
  cases hm

/-- The four headers' statements at the text t. -/
def All (p : Int) (s out t : List Nat) : Prop := At p s out 3 .top t ∧ At p s out 15 .line t ∧ At p s out 23 .block t ∧ At p s out 32 .str t

section
variable {p : Int} {s out : List Nat} (hT : Text s)
include hT

theorem at_top : ∀ (t : List Nat), (∀ u, u.length < t.length → All p s out u) → At p s out 3 .top t
  | [], _ => top_end
  | c :: t, ih => by
    have h1 := ih t (by simp)
    by_cases hw : c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10
    · exact top_white hT hw h1.1
    by_cases h34 : c = 34
    · subst h34
      exact top_quote hT h1.2.2.2
    by_cases hl : c = 47 ∧ t.head? = some 47
    · obtain ⟨rfl, hh⟩ := hl
      cases t with
      | nil => cases hh
      | cons d u =>
        obtain rfl : d = 47 := by simpa using hh
        exact top_line hT (line_step hT (by decide) h1.2.1)
    by_cases hk : c = 47 ∧ t.head? = some 42
    · obtain ⟨rfl, hh⟩ := hk
      cases t with
      | nil => cases hh
      | cons d u =>
        obtain rfl : d = 42 := by simpa using hh
        exact top_block hT (block_step hT (by decide) h1.2.2.1)
    exact top_plain hT hw hl hk h34 h1.1

theorem at_line (t : List Nat) (ih : ∀ u, u.length < t.length → All p s out u) : At p s out 15 .line t := by
  have ht := at_top hT t ih
  cases t with
  | nil => exact line_nil ht
  | cons c t =>
    by_cases h10 : c = 10
    · subst h10
      exact line_nl hT ht
    · exact line_step hT h10 (ih t (by simp)).2.1

theorem at_block : ∀ (t : List Nat), (∀ u, u.length < t.length → All p s out u) → At p s out 23 .block t
  | [], _ => at_none rfl
  | [c], ih => by
    by_cases h42 : c = 42
    · subst h42
      exact at_none (by simp [mini])
    · exact block_step hT h42 (ih [] (by simp)).2.2.1
  | c :: d :: t, ih => by
    by_cases h42 : c = 42
    · subst h42
      by_cases h47 : d = 47
      · subst h47
        exact block_end hT (ih t (by simp; omega)).1
      · exact block_star hT h47 (ih (d :: t) (by simp)).2.2.1
    · exact block_step hT h42 (ih (d :: t) (by simp)).2.2.1

theorem at_str : ∀ (t : List Nat), (∀ u, u.length < t.length → All p s out u) → At p s out 32 .str t
  | [], _ => at_none rfl
  | c :: t, ih => by
    by_cases h34 : c = 34
    · subst h34
      exact str_end hT (ih t (by simp)).1
    by_cases h92 : c = 92
    · subst h92
      cases t with
      | nil => exact at_none (by simp [mini])
      | cons d t => exact str_esc hT (ih t (by simp; omega)).2.2.2
    · exact str_step hT h34 h92 (ih t (by simp)).2.2.2

/-- One induction on the length closes the four loops at once. -/
theorem all : ∀ (N : Nat) (t : List Nat), t.length < N → All p s out t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, t, h =>
    have ih : ∀ u, u.length < t.length → All p s out u := fun u hu => all N u (Nat.lt_of_lt_of_le hu (Nat.le_of_lt_succ h))
    ⟨at_top hT t ih, at_line hT t ih, at_block hT t ih, at_str hT t ih⟩

end

/-! ## The claim, and that the term returns -/

/-- **cJSON_Minify v1.7.10, T's hardened term:** in a buffer of |s| + 1 cells that holds a text s with every string and every block comment closed, no run faults, and a run that returns gives 0 and leaves
the bytes that `minify` keeps, a NUL, and behind it what was there before. -/
theorem cj_claim : CjClaim :=
  claim_of_top fun _ _ _ hT => hdr_of_at fun t => (all hT (t.length + 1) t (Nat.lt_succ_self _)).1

totalise cj_claim

/-- **The same, and it returns.** -/
theorem cj_total (p : Int) (s out : List Nat) (hT : Text s) (hm : minify s = some out) :
    TripleH (RegionAt p (s.length + 1) (bufAt p (s ++ [0]))) (eCl p) (PostC p s out) :=
  cj_claim.tot p s out hT hm

/-- The claim as a sentence about runs, from a store that is the buffer and nothing else: no reachable state faults, and one of them is a return of 0 whose store is the SPEC's buffer. -/
theorem cj_runs (p : Int) (s out : List Nat) (hT : Text s) (hm : minify s = some out) (σ : Store)
    (hσ : RegionAt p (s.length + 1) (bufAt p (s ++ [0])) σ) :
    (∀ c, Steps₂ (eCl p, σ) c → ¬ Faults c) ∧
    ∃ a σ', Steps₂ (eCl p, σ) (.ret a, σ') ∧ Atom.eval a = some (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) ∧
      RegionAt p (s.length + 1) (bufAt p (region s out)) σ' := by
  have hw : Store.WF σ := STU.wf_region (Nat.succ_pos _) hσ
  have hd : Store.Disj σ Store.empty := disj_symm (disj_empty_left σ)
  have hw' : Store.WF (σ ⊎ Store.empty) := by rwa [store_empty_union_right]
  obtain ⟨h1, h2⟩ := cj_total p s out hT hm
  obtain ⟨hsafe, hpost⟩ := h1 σ Store.empty hσ hd hw'
  obtain ⟨a, σ', hs⟩ := h2 σ Store.empty hσ hd hw'
  obtain ⟨v, σq, hv, -, e, -, hval, hreg⟩ := hpost a σ' hs
  rw [store_empty_union_right] at hsafe hs e
  subst e
  exact ⟨hsafe, a, _, hs, by rw [hv, hval], hreg⟩

/-- `{"a" : 1}`, with no premise left: from the store that L2's own operations build, the run returns and the cells are `{"a":1}`, a NUL, `}` and a NUL. -/
theorem cj_D3 : ∃ a σ', Steps₂ (eCl 0, CJR.wst1 CJW.jsonD3) (.ret a, σ') ∧ RegionAt 0 10 (bufAt 0 [123, 34, 97, 34, 58, 49, 125, 0, 125, 0]) σ' := by
  obtain ⟨-, a, σ', hs, -, hr⟩ := cj_runs 0 CJW.sD3 outD3 text_D3.1 text_D3.2 _ pre_D3.1
  exact ⟨a, σ', hs, hr⟩

end Brownfield.CJV

#print axioms Brownfield.CJV.all
#print axioms Brownfield.CJV.cj_claim
#print axioms Brownfield.CJV.cj_claim.tot
#print axioms Brownfield.CJV.cj_total
#print axioms Brownfield.CJV.cj_runs
#print axioms Brownfield.CJV.cj_D3
