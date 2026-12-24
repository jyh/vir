/-
  row 1048 S1 (PREDICTIONS-CJSON-S1): the STATEMENT LAYER of cJSON_Minify v1.7.10 over T's hardened term (CjsonJProbe's `e_cj`), in the form of GreenCaresCountCvJ (one region,
  one state, `vrunVJ`) and with GreenDnJ's division of the work: what is to be proved is stated here, the loops are proved later.
  - The skeleton: the chain of 48 tested blocks and the default, the state `sC` (into, json's index, json's capability, the four phis), the closed instance `eCl p`, each by `rfl`.
  - The claim `CjClaim`: from a buffer that holds a closed text s and its NUL, no run of the term faults, and a run that returns leaves `CJM.region s out`, out the kept bytes. NOT PROVED HERE.
    `Triple` is partial: a term that loops for ever would meet the claim. That this one returns is a statement of its own (`TripleH`), and it is not made here.
  - The loop statement `Hdr`: at a header, in the header's mode, with K kept and t still to be read. It is J1 to J3 of PREDICTIONS-CJSON-INV, Addendum 1, which were tested by running.
  - The in-place writer in three lemmas on lists: `cur_read`, `cur_store`, `cur_end`.
  - `st1`, a store into a lone region, which no program before this one needed, and a stepper with it.
  - Four block lemmas (0 with 2, 3, 47, 48), and `claim_of_top`: the claim follows from the outer loop's statement alone.
  DECLARED (--void-ret): the term returns 0 where the C returns nothing.
-/
import Brownfield.GreenCaresCountCvJ
import Brownfield.RefuteCjson

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.SL (not_dec_true)
open Brownfield.SU (dec_false)
open Brownfield.CJM (Md mini minify region mini_length)

/-! ## The skeleton -/

def DlC : Tm₂ := raiseT cjson_minify_mcvj_body
def FatC : Atom₂ := .fix tunit tunit DlC

/-- T's dispatcher is a `chain` of 48 tested blocks and a default (kernel-checked, every tag). -/
theorem cj_chain : cjson_minify_mcvj_body = chain 0 (splitN 96 cjson_minify_mcvj_body).1 (splitN 96 cjson_minify_mcvj_body).2 := rfl
example : (splitN 96 cjson_minify_mcvj_body).1.length = 48 := rfl

/-- The default (block 48, `return`): `ret 0`, the declared stand-in for `ret void`. -/
def dRetC : Code := .ret (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0)))
theorem cj_default : (splitN 96 cjson_minify_mcvj_body).2 = dRetC := rfl

theorem FatC_subst (k : Nat) (v : Atom₂) : Atom.subst FatC k v = FatC :=
  Atom.subst_wfB FatC v (n := 0) rfl (Nat.zero_le k)

/-- T's state: the tag, the write index (into), the read index (json), json's capability, and the four phis (the loops' tests). -/
def sC (n : Nat) (w j p : Int) (b1 b2 b3 b4 : Bool) : Atom₂ :=
  .pair (.const (.int n)) (.pair (.const (.int w)) (.pair (.const (.int j)) (.pair (.const (.cap p))
    (.pair (.const (.bool b1)) (.pair (.const (.bool b2)) (.pair (.const (.bool b3)) (.pair (.const (.bool b4)) (.const (.int 0)))))))))

/-- The CLOSED instance: json's capability is the region at p. -/
def eCl (p : Int) : Tm₂ := CJ.e_cj.subst 0 (.const (.cap p) : Atom₂)

set_option maxRecDepth 200000 in
theorem eCl_eq (p : Int) : eCl p = .app FatC (sC 0 0 0 p false false false false) := rfl

/-- RefuteCjson's instance is this one at 0. -/
theorem eCl_zero : eCl 0 = CJR.eJ := rfl

theorem goC {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatC)) = some (.const (.int t)))
    (hb : (splitN 96 cjson_minify_mcvj_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatC) Q) : Triple P (.app FatC a) Q :=
  enter t cj_chain ha hv hb h

theorem goRC {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatC)) = some (.const (.int 48)))
    (h : Triple P (((raiseT dRetC).subst 0 v).subst 0 FatC) Q) : Triple P (.app FatC a) Q := by
  rw [← cj_default] at h
  exact enter_default 48 cj_chain ha hv rfl h

theorem jC {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatC a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatC a) Q :=
  jump_congr h ha ha'

/-! ## A store into a lone region: the one rule that the steppers do not have (`ld1` is the load's; `stR` stores into the right one of two) -/

theorem st1 {p : Int} {n : Nat} {f : Int → Int} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {j v : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j), .const (.int v)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (RegionAt p n (Function.update f (p + j) v)) (e.subst 0 (.const (.cap p))) Q) :
    Triple (RegionAt p n f) (.letOp .store as τ e) Q :=
  pre_conseq (fun _ h => emp_sep h) (stR hvs hj (pre_conseq (fun _ h => sep_emp_inv h) hk))

macro "vstepC" : tactic => `(tactic| first
  | vstepVJ
  | (refine st1 rfl ⟨?_, ?_⟩ ?_; omega; omega))

syntax "vrunC " ident : tactic
macro_rules
  | `(tactic| vrunC $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepC; try vnorm $h))))

/-! ## The statement -/

/-- The cells of a buffer at p that holds the list l (0 outside of it, where no region is). -/
def bufAt (p : Int) (l : List Nat) (a : Int) : Int := Int.ofNat (l.getD (a - p).toNat 0)

/-- The buffer while the C runs: the kept bytes K from the start, and behind them what was there before (J2). -/
def cur (s K : List Nat) : List Nat := K ++ (s ++ [0]).drop K.length

/-- The bytes of a C string: no NUL among them. -/
def Text (s : List Nat) : Prop := ∀ c ∈ s, 1 ≤ c ∧ c ≤ 255

/-- The post: the declared 0, and the buffer is the SPEC's. -/
def PostC (p : Int) (s out : List Nat) : Atom₂ → Assn :=
  fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n 0)) ∧ RegionAt p (s.length + 1) (bufAt p (region s out)) σ

/-- ROW 1048's CLAIM: for every closed text, in a buffer of |s| + 1 cells, no run of the term faults, and a run that returns gives 0 and leaves the SPEC's buffer. NOT PROVED HERE. -/
def CjClaim : Prop :=
  ∀ (p : Int) (s out : List Nat), Text s → minify s = some out →
    Triple (RegionAt p (s.length + 1) (bufAt p (s ++ [0]))) (eCl p) (PostC p s out)

/-- The triple from block n's entry, the region's cells being g. -/
def TC (p : Int) (L : Nat) (Q : Atom₂ → Assn) (n : Nat) (w j : Int) (b1 b2 b3 b4 : Bool) (g : Int → Int) : Prop :=
  Triple (RegionAt p L g) (.app FatC (sC n w j p b1 b2 b3 b4)) Q

/-- The loop statement at header n in mode m: pre is read, t is not, K is kept (no longer than pre), and what `mini` keeps of t in this mode completes out. -/
def Hdr (p : Int) (s out : List Nat) (n : Nat) (m : Md) : Prop :=
  ∀ (pre t K r : List Nat) (b1 b2 b3 b4 : Bool), s = pre ++ t → K.length ≤ pre.length → mini t m = some r → out = K ++ r →
    TC p (s.length + 1) (PostC p s out) n (K.length : Int) (pre.length : Int) b1 b2 b3 b4 (bufAt p (cur s K))

/-! ## The in-place writer, on lists -/

/-- A read at or behind the write index reads the old text. -/
theorem cur_read (p : Int) (s K : List Nat) (j : Nat) (h : K.length ≤ j) :
    bufAt p (cur s K) (p + (j : Int)) = Int.ofNat ((s ++ [0]).getD j 0) := by
  have e : (p + (j : Int) - p).toNat = j := by omega
  simp only [bufAt, cur, e, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right h, List.getElem?_drop, Nat.add_sub_of_le h]

/-- A store at the write index keeps one byte more, and changes nothing else. -/
theorem cur_store (p : Int) (s K : List Nat) (c : Nat) (a : Int) (ha : Store.InRegion a p (s.length + 1)) :
    Function.update (bufAt p (cur s K)) (p + (K.length : Int)) (Int.ofNat c) a = bufAt p (cur s (K ++ [c])) a := by
  obtain ⟨h0, h1⟩ := ha
  obtain ⟨m, rfl⟩ : ∃ m : Nat, a = p + (m : Int) := ⟨(a - p).toNat, by omega⟩
  have e : (p + (m : Int) - p).toNat = m := by omega
  have hl : (K ++ [c]).length = K.length + 1 := by simp
  by_cases hm : m = K.length
  · subst hm
    rw [Function.update_self]
    simp only [bufAt, cur, e, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [Function.update_of_ne (by omega)]
    simp only [bufAt, cur, e, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_gt_of_ne hm with h2 | h2
    · rw [List.getElem?_append_left h2, List.getElem?_append_left (by omega), List.getElem?_append_left h2]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_drop, List.getElem?_drop,
        Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega)]

/-- The last store, the NUL at the write index, makes the SPEC's buffer. -/
theorem cur_end (s out : List Nat) : cur s (out ++ [0]) = region s out := by
  simp [cur, region]

/-! ## Four blocks -/

/-- A cell that is a byte and whose low 8 bits are 0 is 0. -/
theorem of_b8_zero {c : Int} (h0 : 0 ≤ c) (h1 : c ≤ 255) (h : BitVec.ofInt 8 c = 0) : c = 0 := by
  have h2 := toNat8 h0 h1
  rw [h] at h2
  have h3 : (0 : BitVec 8).toNat = 0 := rfl
  omega

section
variable (p : Int) (L : Nat) (Q : Atom₂ → Assn) (w j : Int) (b1 b2 b3 b4 : Bool) (g : Int → Int)

/-- Block 48 (the default): `ret 0`. -/
theorem c48 (hQ : ∀ σ, RegionAt p L g σ → Q (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) σ) : TC p L Q 48 w j b1 b2 b3 b4 g := by
  unfold TC; refine goRC rfl rfl ?_; unfold dRetC
  vrunVJ FatC_subst; exact ret_rule' rfl hQ

/-- Block 47 (`while.end102`): the NUL is stored at the write index. -/
theorem c47 (hw0 : 0 ≤ w) (hwL : w < (L : Int)) (H : TC p L Q 48 w j b1 b2 b3 b4 (Function.update g (p + w) 0)) : TC p L Q 47 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 47 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC H rfl rfl

/-- Block 3 (the outer loop's test): the byte at the read index, a NUL or not. -/
theorem c3 (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (H4 : g (p + j) ≠ 0 → TC p L Q 4 w j b1 b2 b3 b4 g) (H47 : g (p + j) = 0 → TC p L Q 47 w j b1 b2 b3 b4 g) : TC p L Q 3 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 3 rfl rfl rfl ?_; vrunVJ FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jC (H4 fun h => not_dec_true hc (by rw [h]; rfl)) rfl rfl
  · exact jC (H47 (of_b8_zero hb.1 hb.2 (dec_false hc))) rfl rfl

/-- Blocks 0 and 2 (the entry): json is not NULL, and the loop begins. -/
theorem c0 (H3 : TC p L Q 3 0 0 b1 b2 b3 b4 g) : TC p L Q 0 0 0 b1 b2 b3 b4 g := by
  unfold TC; refine goC 0 rfl rfl rfl ?_; vrunVJ FatC_subst
  refine goC 2 rfl rfl rfl ?_; vrunVJ FatC_subst
  exact jC H3 rfl rfl

end

/-- **The claim follows from the outer loop's statement.** -/
theorem claim_of_top (h : ∀ (p : Int) (s out : List Nat), Text s → Hdr p s out 3 .top) : CjClaim := by
  intro p s out hs hm
  rw [eCl_eq]
  exact c0 p _ _ _ _ _ _ _ (h p s out hs [] s [] out false false false false rfl (Nat.le_refl 0) hm rfl)

/-- The way out of the outer loop: at the NUL, blocks 3, 47 and 48 end in the post. -/
theorem top_nil (p : Int) (s out : List Nat) (b1 b2 b3 b4 : Bool) (h : out.length ≤ s.length) :
    TC p (s.length + 1) (PostC p s out) 3 (out.length : Int) (s.length : Int) b1 b2 b3 b4 (bufAt p (cur s out)) := by
  have hr : bufAt p (cur s out) (p + (s.length : Int)) = 0 := by
    rw [cur_read p s out s.length h]; simp
  refine c3 p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by rw [hr]; decide) (fun h0 => absurd hr h0) fun _ => ?_
  refine c47 p _ _ _ _ _ _ _ _ _ (by omega) (by omega) ?_
  refine c48 p _ _ _ _ _ _ _ _ _ fun σ hσ => ⟨rfl, ?_⟩
  have hc := fun a ha => (cur_store p s out 0 a ha).trans (by rw [cur_end])
  exact SR.regionAt_congr hc hσ

/-! ## The claim is not empty, and a run agrees with it: `{"a" : 1}` -/

def outD3 : List Nat := [123, 34, 97, 34, 58, 49, 125]

theorem text_D3 : Text CJW.sD3 ∧ minify CJW.sD3 = some outD3 := by
  constructor
  · unfold Text; decide
  · decide +kernel

/-- A store meets the claim's precondition: RefuteCjson's, built by L2's operations. -/
theorem pre_D3 : RegionAt 0 (CJW.sD3.length + 1) (bufAt 0 (CJW.sD3 ++ [0])) (CJR.wst1 CJW.jsonD3) ∧ Store.WF (CJR.wst1 CJW.jsonD3) := by
  obtain ⟨h, hw⟩ := CJR.pre1 CJW.jsonD3 (by decide) (by decide +kernel) (by decide) (by decide)
  refine ⟨SR.regionAt_congr (fun a ha => ?_) h, hw⟩
  obtain ⟨h0, h1⟩ := ha
  have hc : ∀ i < CJW.jsonD3.length, SRW.byteAt 0 CJW.jsonD3 (Int.ofNat i) = bufAt 0 (CJW.sD3 ++ [0]) (Int.ofNat i) := by decide
  have hL : ((CJW.sD3.length + 1 : Nat) : Int) = 10 := rfl
  have hJ : CJW.jsonD3.length = 10 := rfl
  have h2 := hc a.toNat (by omega)
  rwa [show Int.ofNat a.toNat = a from Int.toNat_of_nonneg h0] at h2

/-- The term's run from that store ends with the cells of the post. -/
theorem post_D3 : CJR.endCells 10 (runIR 8000 (.run (lowerT (eCl 0)) [] [], CJR.wst1 CJW.jsonD3)) =
    some ((List.range 10).map fun i => some (bufAt 0 (region CJW.sD3 outD3) (Int.ofNat i))) := by
  rw [eCl_zero, CJR.v_D3]; decide +kernel

end Brownfield.CJV

#print axioms Brownfield.CJV.cj_chain
#print axioms Brownfield.CJV.eCl_eq
#print axioms Brownfield.CJV.cur_read
#print axioms Brownfield.CJV.cur_store
#print axioms Brownfield.CJV.cur_end
#print axioms Brownfield.CJV.c3
#print axioms Brownfield.CJV.c0
#print axioms Brownfield.CJV.claim_of_top
#print axioms Brownfield.CJV.top_nil
#print axioms Brownfield.CJV.text_D3
#print axioms Brownfield.CJV.pre_D3
#print axioms Brownfield.CJV.post_D3
