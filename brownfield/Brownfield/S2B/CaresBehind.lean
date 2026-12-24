/-
  row 1094, step 2 (PREDICTIONS-CARES-BEHIND): THE CHECKED NAME WRITER OF c-ares 1.11.0 (CVE-2016-5180), WHEREVER THE NAME LIES, right behind the buffer too. CaresFull.lean's `wv_fault_full` asks that the name does not lie in the first |out| cells from the buffer's start (`hap`), for its proof looks at a buffer of |out| cells. That is the place where the unchecked writer changes the name.
  - Part 1: a place above everything, and the exchange of two pointers. Part 2: the bytes of a name that is moved.
  - Part 3: `wv_fault_any`: `wv_fault_full` without `hap`. The name is moved to a free place, the old theorem speaks there, and Rename.lean brings the run back.
  - Part 4: `wvc_fault_any`: `wvc_fault_full` without `hap`, at the machine: its text, put in by a script.
  `hap` is gone and two premises have come to the source's theorem: the caller's other cells do not lie on the name or the buffer (`hd`), and the store is sound (`hw`). The machine's theorem had both.
-/
import Brownfield.Rename
import Brownfield.S2B.CaresFull

namespace Brownfield.S2BXR
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR bsN byt put)
open Brownfield.CS (enc)
open Brownfield.CP (labsLt)
open Brownfield
open Brownfield.S2BXE (Held frameR frameH)
open Brownfield.SMR (afV)
open Brownfield.CFT (left_H right_R right_H)
open Brownfield.STU (Apart lookupU lookupUH lookupR_left region_inv region_lookup wf_union disj_of_apart sep_union wf_region apart_region)
open Brownfield.WS (regSt regSt_at)
open Brownfield.S2BXN (wv_name_kept)
open Brownfield.S2BXF (two_inv wv_fault_full wv_af_open)
open Brownfield.REN (renC renT renV Twin Sep Out Same fault_renamed)

/-! ## 1. A free place, and an exchange -/

theorem below (s : Finset Int) : ∃ m, ∀ a ∈ s, a ≤ m := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun a h => absurd h (Finset.notMem_empty a)⟩
  | insert b s _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max b m, fun a h => ?_⟩
    rcases Finset.mem_insert.1 h with e | h
    · rw [e]
      exact le_max_left _ _
    · exact (hm a h).trans (le_max_right _ _)

/-- A store is finite: there is a place at or above b with every region and every cell below it. -/
theorem above (σ : Store) (b : Int) : ∃ x, b ≤ x ∧ (∀ p n, σ.R.lookup p = some n → p < x) ∧ ∀ a v, σ.H.lookup a = some v → a < x := by
  obtain ⟨m₁, h₁⟩ := below σ.R.keys
  obtain ⟨m₂, h₂⟩ := below σ.H.keys
  refine ⟨max b (max (m₁ + 1) (m₂ + 1)), le_max_left _ _, fun p n hp => ?_, fun a v ha => ?_⟩
  · have h := h₁ p (Finmap.mem_keys.2 (Finmap.mem_iff.2 ⟨n, hp⟩))
    exact lt_of_lt_of_le (Int.lt_add_one_of_le h) ((le_max_left _ _).trans (le_max_right _ _))
  · have h := h₂ a (Finmap.mem_keys.2 (Finmap.mem_iff.2 ⟨v, ha⟩))
    exact lt_of_lt_of_le (Int.lt_add_one_of_le h) ((le_max_right _ _).trans (le_max_right _ _))

/-- a and b change places. -/
def sw (a b p : Int) : Int := if p = a then b else if p = b then a else p

theorem sw_a (a b : Int) : sw a b a = b := if_pos rfl

theorem sw_b {a b : Int} (h : b ≠ a) : sw a b b = a := by
  unfold sw
  rw [if_neg h, if_pos rfl]

theorem sw_o {a b p : Int} (h₁ : p ≠ a) (h₂ : p ≠ b) : sw a b p = p := by
  unfold sw
  rw [if_neg h₁, if_neg h₂]

theorem sw_inj (a b : Int) : Function.Injective (sw a b) := by
  intro p q h
  unfold sw at h
  split_ifs at h <;> omega

/-! ## 2. A name that is moved -/

theorem bsN_move {x name : Int} {g fn : Int → Int} (hg : ∀ j, g (x + j) = fn (name + j)) : ∀ (k : Nat) (o : Int), bsN x g k o = bsN name fn k o
  | 0, _ => rfl
  | k + 1, o => by
    have e : byt x g o = byt name fn o := by
      unfold byt
      rw [hg]
    show byt x g o :: bsN x g k (o + 1) = byt name fn o :: bsN name fn k (o + 1)
    rw [e, bsN_move hg k (o + 1)]

theorem bsR_move {x name : Int} {g fn : Int → Int} (hg : ∀ j, g (x + j) = fn (name + j)) (L o : Int) : bsR x g L o = bsR name fn L o :=
  bsN_move hg _ _

/-- The cells of a store that holds two regions lie in them. -/
theorem two_H {name q0 : Int} {Ln N : Nat} {fn g : Int → Int} {τ : Store} (h : (RegionAt name Ln fn ∗ RegionAt q0 N g) τ) {a v : Int}
    (ha : τ.H.lookup a = some v) : Store.InRegion a name Ln ∨ Store.InRegion a q0 N := by
  obtain ⟨σ1, σ2, -, rfl, h1, h2⟩ := h
  rcases lookupUH ha with ha | ha
  · rw [h1.2 a] at ha
    by_cases hc : Store.InRegion a name Ln
    · exact .inl hc
    · rw [if_neg hc] at ha
      cases ha
  · rw [h2.2 a] at ha
    by_cases hc : Store.InRegion a q0 N
    · exact .inr hc
    · rw [if_neg hc] at ha
      cases ha

/-- They begin at two places. -/
theorem two_ne {name q0 : Int} {Ln N : Nat} {fn g : Int → Int} {τ : Store} (h : (RegionAt name Ln fn ∗ RegionAt q0 N g) τ) : name ≠ q0 := by
  intro e
  obtain ⟨σ1, σ2, ⟨-, hdR⟩, -, h1, h2⟩ := h
  rw [e] at h1
  exact hdR _ (Finmap.mem_iff.2 ⟨Ln, region_lookup h1⟩) (Finmap.mem_iff.2 ⟨N, region_lookup h2⟩)

/-! ## 3. The source -/

set_option maxRecDepth 200000 in
/-- No pointer stands in the writer's text. -/
theorem wv_fix (f : Int → Int) : renT f (lowerT eTyW) = lowerT eTyW := by
  rw [lift_tyW]
  by_kernel

/-- **The buffer is too short, wherever the name lies.** `wv_fault_full` without its premise on the place: a run of the writer faults, each of the buffer's Lq cells holds the byte that `out` has in its place, and every cell that is neither the name's nor the buffer's is as it was. -/
theorem wv_fault_any (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hlong : (Lq : Int) < ((enc (bsR name fn z 0)).1.length : Int))
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf) (hw : Store.WF (σ ⊎ σf)) :
    ∃ S, Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyW, σ ⊎ σf) S ∧ Faults S ∧ S.2.R = (σ ⊎ σf).R ∧
      (∀ b, ¬ Store.InRegion b name Ln → ¬ Store.InRegion b q0 Lq → S.2.H.lookup b = (σ ⊎ σf).H.lookup b) ∧
      ∀ i : Nat, i < Lq → S.2.H.lookup (q0 + (i : Int)) = some (((enc (bsR name fn z 0)).1.getD i 0 : Nat) : Int) := by
  have hLn : 0 < Ln := by omega
  have rn : (σ ⊎ σf).R.lookup name = some Ln := lookupR_left (right_R (sep_comm hP))
  have rq : (σ ⊎ σf).R.lookup q0 = some Lq := lookupR_left (right_R hP)
  have hLq : 0 < Lq := hw.pos q0 Lq rq
  have hnq : name ≠ q0 := two_ne hP
  -- the name's new place
  obtain ⟨x, hxq, hxR, hxH⟩ := above (σ ⊎ σf) (q0 + ((enc (bsR name fn z 0)).1.length : Int))
  have hxn : name ≠ x := by
    have := hxR name Ln rn
    omega
  have hqx : q0 ≠ x := by omega
  obtain ⟨g, hg⟩ : ∃ g : Int → Int, ∀ j, g (x + j) = fn (name + j) := ⟨fun a => fn (a - x + name), fun j => congrArg fn (by omega)⟩
  have ex : bsR x g z 0 = bsR name fn z 0 := bsR_move hg z 0
  have a1 := regSt_at x Ln g
  have a2 := regSt_at q0 Lq fq
  have w1 := wf_region hLn a1
  have w2 := wf_region hLq a2
  have ap : Apart (regSt x Ln g) (regSt q0 Lq fq) := apart_region a1 a2 (Or.inr (by omega))
  have hP' : (RegionAt x Ln g ∗ RegionAt q0 Lq fq) (regSt x Ln g ⊎ regSt q0 Lq fq) := sep_union (disj_of_apart w1 w2 ap) a1 a2
  have w' := wf_union w1 w2 ap
  -- the caller's other cells lie below the new place, and not in the buffer
  have fx : ∀ p n, σf.R.lookup p = some n → ∀ a, Store.InRegion a p n → a < x := fun p n hp a ha => by
    obtain ⟨v, hv⟩ := Finmap.mem_iff.1 ((hw.domH a).2 ⟨p, n, frameR hd hp, ha⟩)
    exact hxH a v hv
  have fn' : ∀ p n, σf.R.lookup p = some n → p ≠ name := fun p n hp e =>
    hd.2 p (Finmap.mem_iff.2 ⟨Ln, by rw [e]; exact right_R (sep_comm hP)⟩) (Finmap.mem_iff.2 ⟨n, hp⟩)
  have fq' : ∀ p n, σf.R.lookup p = some n → p ≠ q0 := fun p n hp e =>
    hd.2 p (Finmap.mem_iff.2 ⟨Lq, by rw [e]; exact right_R hP⟩) (Finmap.mem_iff.2 ⟨n, hp⟩)
  have hd' : Store.Disj (regSt x Ln g ⊎ regSt q0 Lq fq) σf := by
    refine ⟨fun a ha hb => ?_, fun p ha hb => ?_⟩
    · obtain ⟨p, n, hp, hin⟩ := (w'.domH a).1 ha
      obtain ⟨v, hv⟩ := Finmap.mem_iff.1 hb
      rcases two_inv hP' hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have h1 := hxH a v (frameH hd hv)
        rw [e1] at hin
        have h2 := hin.1
        omega
      · rw [e1, e2] at hin
        exact hd.1 a (Finmap.mem_iff.2 ⟨_, right_H hP hin⟩) hb
    · obtain ⟨n, hn⟩ := Finmap.mem_iff.1 ha
      obtain ⟨m, hm⟩ := Finmap.mem_iff.1 hb
      rcases two_inv hP' hn with ⟨e1, -⟩ | ⟨e1, -⟩
      · have := hxR p m (frameR hd hm)
        omega
      · exact fq' p m hm e1
  have tR : ∀ p n, ((regSt x Ln g ⊎ regSt q0 Lq fq) ⊎ σf).R.lookup p = some n → (p = x ∧ n = Ln) ∨ (p = q0 ∧ n = Lq) ∨ σf.R.lookup p = some n := fun p n hp => by
    rcases lookupU hp with h | h
    · rcases two_inv hP' h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  have uR : ∀ p n, (σ ⊎ σf).R.lookup p = some n → (p = name ∧ n = Ln) ∨ (p = q0 ∧ n = Lq) ∨ σf.R.lookup p = some n := fun p n hp => by
    rcases lookupU hp with h | h
    · rcases two_inv hP h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  have rx : ((regSt x Ln g ⊎ regSt q0 Lq fq) ⊎ σf).R.lookup x = some Ln := lookupR_left (right_R (sep_comm hP'))
  have rq' : ((regSt x Ln g ⊎ regSt q0 Lq fq) ⊎ σf).R.lookup q0 = some Lq := lookupR_left (right_R hP')
  -- the two stores are twins
  have ht : Twin (sw x name) (σ ⊎ σf) ((regSt x Ln g ⊎ regSt q0 Lq fq) ⊎ σf) := by
    refine ⟨fun p => ?_, fun p n hp i h0 hi => ?_⟩
    · by_cases h1 : p = x
      · rw [h1, sw_a]
        exact rn.trans rx.symm
      · by_cases h2 : p = name
        · rw [h2, sw_b hxn]
          have n1 : (σ ⊎ σf).R.lookup x = none := by
            cases h : (σ ⊎ σf).R.lookup x with
            | none => rfl
            | some n => exact absurd (hxR x n h) (by omega)
          have n2 : ((regSt x Ln g ⊎ regSt q0 Lq fq) ⊎ σf).R.lookup name = none := by
            cases h : ((regSt x Ln g ⊎ regSt q0 Lq fq) ⊎ σf).R.lookup name with
            | none => rfl
            | some n =>
              rcases tR name n h with ⟨e, -⟩ | ⟨e, -⟩ | h
              · exact absurd e hxn
              · exact absurd e hnq
              · exact absurd rfl (fn' name n h)
          exact n1.trans n2.symm
        · rw [sw_o h1 h2]
          cases h : (σ ⊎ σf).R.lookup p with
          | some n =>
            rcases uR p n h with ⟨e, -⟩ | ⟨e, e'⟩ | h
            · exact absurd e h2
            · rw [e, e']
              exact rq'.symm
            · exact (frameR hd' h).symm
          | none =>
            cases h' : ((regSt x Ln g ⊎ regSt q0 Lq fq) ⊎ σf).R.lookup p with
            | none => rfl
            | some n =>
              rcases tR p n h' with ⟨e, -⟩ | ⟨e, -⟩ | h''
              · exact absurd e h1
              · rw [e, rq] at h
                cases h
              · rw [frameR hd h''] at h
                cases h
    · rcases tR p n hp with ⟨e, e'⟩ | ⟨e, e'⟩ | h
      · rw [e, sw_a]
        rw [e'] at hi
        have h1 := left_H (σ₂ := σf) (right_H (sep_comm hP) (show Store.InRegion (name + i) name Ln from ⟨by omega, by omega⟩))
        have h2 := left_H (σ₂ := σf) (right_H (sep_comm hP') (show Store.InRegion (x + i) x Ln from ⟨by omega, by omega⟩))
        rw [h1, h2, hg]
      · rw [e, sw_o hqx (Ne.symm hnq)]
        rw [e'] at hi
        have hin : Store.InRegion (q0 + i) q0 Lq := ⟨by omega, by omega⟩
        exact (left_H (right_H hP hin)).trans (left_H (right_H hP' hin)).symm
      · have hin : Store.InRegion (p + i) p n := ⟨by omega, by omega⟩
        have hpx : p ≠ x := by
          have := hxR p n (frameR hd h)
          omega
        rw [sw_o hpx (fn' p n h)]
        obtain ⟨v, hv⟩ := Finmap.mem_iff.1 ((hw.domH (p + i)).2 ⟨p, n, frameR hd h, hin⟩)
        rcases lookupUH hv with hv' | hv'
        · exfalso
          rcases two_H hP hv' with hc | hc
          · exact hw.disj p name n Ln (frameR hd h) rn (fn' p n h) _ hin hc
          · exact hw.disj p q0 n Lq (frameR hd h) rq (fq' p n h) _ hin hc
        · exact (frameH hd hv').trans (frameH hd' hv').symm
  have dτ : Sep ((regSt x Ln g ⊎ regSt q0 Lq fq) ⊎ σf).R := by
    intro p q n m hp hq hne a ha hb
    rcases tR p n hp with ⟨e, e'⟩ | ⟨e, e'⟩ | h <;> rcases tR q m hq with ⟨u, u'⟩ | ⟨u, u'⟩ | k
    · exact hne (e.trans u.symm)
    · rw [e] at ha
      rw [u, u'] at hb
      have h1 := ha.1
      have h2 := hb.2
      omega
    · rw [e] at ha
      have h1 := ha.1
      have h2 := fx q m k a hb
      omega
    · rw [e, e'] at ha
      rw [u] at hb
      have h1 := hb.1
      have h2 := ha.2
      omega
    · exact hne (e.trans u.symm)
    · rw [e, e'] at ha
      exact hw.disj q0 q Lq m rq (frameR hd k) (Ne.symm (fq' q m k)) a ha hb
    · rw [u] at hb
      have h1 := hb.1
      have h2 := fx p n h a ha
      omega
    · rw [u, u'] at hb
      exact hw.disj p q0 n Lq (frameR hd h) rq (fq' p n h) a ha hb
    · exact hw.disj p q n m (frameR hd h) (frameR hd k) hne a ha hb
  -- the old theorem, at the new place
  obtain ⟨S, hS, hF, hR, hH, hq⟩ := wv_fault_full q0 x z Lq Ln fq g hz0 hzL (by rw [hg]; exact hzero) (fun j h0 h1 => by rw [hg]; exact hnz j h0 h1)
    (by rw [ex]; exact hlab) (by rw [ex]; exact hlong) (Or.inr (by rw [ex]; exact hxq)) _ σf hP'
  have hav : ∀ v ∈ ([.const (.cap x), .const (.cap q0)] : List Atom₂).map valOf, afV v = true := by
    intro v hv
    have hv' : v ∈ [VIRC.Val.const (.cap x), VIRC.Val.const (.cap q0)] := hv
    rcases List.mem_cons.1 hv' with e | hv'
    · rw [e]; rfl
    · rcases List.mem_cons.1 hv' with e | hv'
      · rw [e]; rfl
      · cases hv'
  have hvs : ([.const (.cap name), .const (.cap q0)] : List Atom₂).map valOf = (([.const (.cap x), .const (.cap q0)] : List Atom₂).map valOf).map (renV (sw x name)) := by
    show [VIRC.Val.const (.cap name), VIRC.Val.const (.cap q0)] = [VIRC.Val.const (.cap (sw x name x)), VIRC.Val.const (.cap (sw x name q0))]
    rw [sw_a, sw_o hqx (Ne.symm hnq)]
  obtain ⟨S', hS', hF', ht', -, s2⟩ := fault_renamed (sw_inj x name) eTyW [.const (.cap x), .const (.cap q0)] [.const (.cap name), .const (.cap q0)] 2 wv_wfB wv_fnOk
    rfl (wv_good x q0) rfl (wv_good name q0) wv_af_open hav (wv_fix _) hvs ht hw.disj dτ hS hF
  refine ⟨S', hS', hF', s2.1, fun b h1 h2 => ?_, fun i hi => ?_⟩
  · by_cases hb : Out (σ ⊎ σf) b
    · exact s2.2 b hb
    · obtain ⟨p, hb⟩ := not_forall.1 hb
      obtain ⟨n, hb⟩ := not_forall.1 hb
      obtain ⟨hp, hin⟩ := Classical.not_imp.1 hb
      have hin := not_not.1 hin
      rcases uR p n hp with ⟨e, e'⟩ | ⟨e, e'⟩ | h
      · rw [e, e'] at hin
        exact absurd hin h1
      · rw [e, e'] at hin
        exact absurd hin h2
      · have hpx : p ≠ x := by
          have := hxR p n hp
          omega
        have i1 := hin.1
        have i2 := hin.2
        have c1 := ht'.cell p n (by rw [hR]; exact frameR hd' h) (b - p) (by omega) (by omega)
        have c2 := ht.cell p n (frameR hd' h) (b - p) (by omega) (by omega)
        rw [sw_o hpx (fn' p n h), show p + (b - p) = b by omega] at c1 c2
        have hbx : ¬ Store.InRegion b x Ln := fun hc => by
          have h3 := hc.1
          have h4 := fx p n h b hin
          omega
        exact c1.trans ((hH b hbx h2).trans c2.symm)
  · have c1 := ht'.cell q0 Lq (by rw [hR]; exact rq') (i : Int) (by omega) (by omega)
    rw [sw_o hqx (Ne.symm hnq), hq i hi, ex] at c1
    exact c1

/-! ## 4. The machine -/

/-- **`wvc_fault_full` wherever the name lies:** the bytes do not fit, the machine ends in FAULT, the caller's other cells and the name are as they were, and the buffer holds the first Lq bytes. The name may begin right behind the buffer. -/
theorem wvc_fault_any (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hlong : (Lq : Int) < ((enc (bsR name fn z 0)).1.length : Int))
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hnR : (σ ⊎ σf).R.lookup name = some Ln) (hqR : (σ ⊎ σf).R.lookup q0 = some Lq)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOf ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base)
    (hp : p = S3.lower3 ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γw eTyW []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a)
    (hEnv : 8 * 46 ≤ Ly.env0.toNat - Ly.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ Ly.rsp0.toNat + 8 - Ly.stkLo.toNat) :
    ∃ mm, ∃ m', S3.R3 C p Ly (.fault, m') (X86.runP p mm cpu) ∧ Held σf (X86.runP p mm cpu).mem ∧
      (∀ i : Nat, i < Ln → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay name) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (fn (name + (i : Int)))) ∧
      ∀ i : Nat, i < Lq → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay q0) (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc (bsR name fn z 0)).1.getD i 0) := by
  obtain ⟨S, hS, hF, hSR, hSH, hSq⟩ := wv_fault_any q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hlong σ σf hP hd hw
  have h := S3.B.G.compile_x86_checked_fault Γw [true, true] eTyW wvTr [.const (.cap name), .const (.cap q0)] _
    wv_typedB wv_wfB wv_fnOk wv_ok2 (wv_hlen name q0) (wv_good name q0)
    wv_hT (envRel_cap2 hnR hqR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (wv_srcInRange_typed name q0 Ln (σ ⊎ σf) hnR (by have := hpl name Ln hnR; omega)) S hS hF
  obtain ⟨mm, m', hR, -, hm', hRR⟩ := WRD.left_of_noRes h (RT.roomy_noRes ev_roomy rfl hEnv hStk)
  refine ⟨mm, m', hR, fun q n hq i hi v hv' => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hb : ∀ f x n', (∃ P : Assn, (P ∗ RegionAt x n' f) σ) → ¬ Store.InRegion (q + (i : Int)) x n' := by
      rintro f x n' ⟨P, hx⟩ hin
      exact hd.1 _ (Finmap.mem_iff.2 ⟨_, CFT.right_H hx hin⟩) (Finmap.mem_iff.2 ⟨v, hv'⟩)
    have hRq : S.2.R.lookup q = some n := by
      rw [hSR]
      exact frameR hd hq
    have hHq : S.2.H.lookup (q + (i : Int)) = some v :=
      (hSH _ (hb fn name Ln ⟨_, sep_comm hP⟩) (hb fq q0 Lq ⟨_, hP⟩)).trans (frameH hd hv')
    exact S3.B.G.readback_cell_fault hR hm' hRR hlive hRq hi hHq
  · have hin : Store.InRegion (name + (i : Int)) name Ln := ⟨by omega, by omega⟩
    have hRn : S.2.R.lookup name = some Ln := by
      rw [hSR]
      exact hnR
    have hk := (wv_name_kept q0 name Ln (Ne.symm (two_ne hP)) hw hnR S hS).2 i hi
    exact S3.B.G.readback_cell_fault hR hm' hRR hlive hRn hi (hk.trans (CFT.left_H (CFT.right_H (sep_comm hP) hin)))
  · have hRq : S.2.R.lookup q0 = some Lq := by
      rw [hSR]
      exact hqR
    exact (S3.B.G.readback_cell_fault hR hm' hRR hlive hRq hi (hSq i hi)).trans (BitVec.ofInt_natCast 64 _)

end Brownfield.S2BXR

#print axioms Brownfield.S2BXR.wv_fix
#print axioms Brownfield.S2BXR.wv_fault_any
#print axioms Brownfield.S2BXR.wvc_fault_any
