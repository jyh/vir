/-
  STATUS-vir row 1034, part (1) (PREDICTIONS-STEPS-Z-PACKED.md): what a label of a loop over packed strings may assume. StepsCheckZK's ZP names
  one zero cell; ZN counts: at least x of the next Z src cells have a zero low byte, and the first nz of them are known not to. A step past a NUL
  then needs no fact about the cell that it drops, and a step past a byte needs nz.
-/
import Brownfield.StepsCheckZK

namespace Brownfield.NSZN
open VIRC S3 K7 Brownfield.NSZK

/-- The src cell at the claim's index + k has a zero low byte, as the test reads it. -/
def nul (m : WMem) (p : LP) (k : Nat) : Bool :=
  decide (BitVec.ofInt 8 (m (cellAddr p.b (BitVec.ofInt 64 (p.i.toInt + (k : Int))))).toInt = 0)

/-- How many of the first n cells from the index are `nul`. -/
def nuls (m : WMem) (p : LP) (n : Nat) : Nat := (List.range n).countP (nul m p)

/-- ZN: the Z cells from the index are in the src capability; at least x of them are `nul`; the first nz are among them and are not; no dst cell
    has the address of one of them. -/
def ZN (m : WMem) (p : LP) (nz : Nat) : Prop :=
  0 ≤ p.i.toInt ∧ p.i.toInt + (p.Z : Int) ≤ p.l.toInt ∧ p.x.toNat ≤ nuls m p p.Z ∧ (∀ k, k < nz → k < p.Z ∧ nul m p k = false) ∧
  ∀ k, k < p.Z → ∀ j : W, 0 ≤ j.toInt → j.toInt < p.dl.toInt → cellAddr p.db j ≠ cellAddr p.b (BitVec.ofInt 64 (p.i.toInt + (k : Int)))

/-- The known cells come first and the zero cells are among the others. -/
theorem ZN.le {m : WMem} {p : LP} {nz : Nat} (h : ZN m p nz) : nz + p.x.toNat ≤ p.Z := by
  obtain ⟨-, -, hx, hk, -⟩ := h
  have hnz : nz ≤ p.Z := by
    rcases Nat.eq_zero_or_pos nz with h0 | h0
    · omega
    · have := (hk (nz - 1) (by omega)).1; omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hnz
  have h1 : nuls m p p.Z ≤ r := by
    unfold nuls
    rw [hr, List.range_add, List.countP_append]
    have h0 : (List.range nz).countP (nul m p) = 0 := by
      rw [List.countP_eq_zero]
      intro k hkm
      rw [(hk k (List.mem_range.mp hkm)).2]
      simp
    have h2 := List.countP_le_length (p := nul m p) (l := (List.range r).map (nz + ·))
    rw [List.length_map, List.length_range] at h2
    omega
  omega

/-- The cell k of the next index is the cell k + 1 of this one. -/
theorem nul_succ {m : WMem} {p q : LP} (hb : q.b = p.b) (hi : q.i.toInt = p.i.toInt + 1) (k : Nat) : nul m q k = nul m p (k + 1) := by
  unfold nul
  rw [hb, hi, show p.i.toInt + 1 + (k : Int) = p.i.toInt + ((k + 1 : Nat) : Int) by omega]

/-- One cell dropped from the front: the count falls by that cell. -/
theorem nuls_succ {m : WMem} {p q : LP} (hb : q.b = p.b) (hi : q.i.toInt = p.i.toInt + 1) (n : Nat) :
    nuls m p (n + 1) = nuls m q n + (if nul m p 0 = true then 1 else 0) := by
  unfold nuls
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  congr 1
  apply List.countP_congr
  intro k _
  rw [nul_succ hb hi k]
  rfl

/-- What a step of the index by one keeps, whatever the cell it drops. -/
theorem ZN.step {m : WMem} {p q : LP} {nz : Nat} (h : ZN m p nz) (hb : q.b = p.b) (hl : q.l = p.l) (hdb : q.db = p.db) (hdl : q.dl = p.dl)
    (hi : q.i.toInt = p.i.toInt + 1) (hZ : q.Z + 1 = p.Z) (hx : q.x.toNat ≤ nuls m q q.Z) : ZN m q (nz - 1) := by
  obtain ⟨h0, h1, -, hk, hd⟩ := h
  refine ⟨by omega, by rw [hl]; omega, hx, fun k hkn => ?_, fun k hkZ j hj1 hj2 => ?_⟩
  · have := hk (k + 1) (by omega)
    exact ⟨by omega, by rw [nul_succ hb hi]; exact this.2⟩
  · rw [hdl] at hj2
    have := hd (k + 1) (by omega) j hj1 hj2
    rw [hdb, hb, hi, show p.i.toInt + 1 + (k : Int) = p.i.toInt + ((k + 1 : Nat) : Int) by omega]
    exact this

/-- Past a NUL, or past a cell of which nothing is known: x falls by one. -/
theorem ZN.past_nul {m : WMem} {p q : LP} {nz : Nat} (h : ZN m p nz) (hb : q.b = p.b) (hl : q.l = p.l) (hdb : q.db = p.db) (hdl : q.dl = p.dl)
    (hi : q.i.toInt = p.i.toInt + 1) (hZ : q.Z + 1 = p.Z) (hx : q.x.toNat + 1 ≤ p.x.toNat) : ZN m q (nz - 1) := by
  refine h.step hb hl hdb hdl hi hZ ?_
  have h2 := h.2.2.1
  rw [← hZ, nuls_succ hb hi] at h2
  split at h2 <;> omega

/-- Past a byte that is known not to be a NUL: x stays. -/
theorem ZN.past_byte {m : WMem} {p q : LP} {nz : Nat} (h : ZN m p nz) (hnz : 1 ≤ nz) (hb : q.b = p.b) (hl : q.l = p.l) (hdb : q.db = p.db)
    (hdl : q.dl = p.dl) (hi : q.i.toInt = p.i.toInt + 1) (hZ : q.Z + 1 = p.Z) (hx : q.x.toNat ≤ p.x.toNat) : ZN m q (nz - 1) := by
  refine h.step hb hl hdb hdl hi hZ ?_
  have h2 := h.2.2.1
  rw [← hZ, nuls_succ hb hi, (h.2.2.2.1 0 (by omega)).2] at h2
  simpa using hx.trans h2

/-- A test showed that the first cell that is not known is not a NUL. -/
theorem ZN.learn {m : WMem} {p : LP} {nz : Nat} (h : ZN m p nz) (hx : 1 ≤ p.x.toNat) (hc : nul m p nz = false) : ZN m p (nz + 1) := by
  have hle := h.le
  obtain ⟨h0, h1, h2, hk, hd⟩ := h
  refine ⟨h0, h1, h2, fun k hkn => ?_, hd⟩
  rcases Nat.lt_or_ge k nz with h3 | h3
  · exact hk k h3
  · obtain rfl : k = nz := by omega
    exact ⟨by omega, hc⟩

/-- A store into the dst capability touches none of the Z cells. -/
theorem ZN.store {m : WMem} {p : LP} {nz : Nat} {j x : W} (h : ZN m p nz) (h1 : 0 ≤ j.toInt) (h2 : j.toInt < p.dl.toInt) :
    ZN (Function.update m (cellAddr p.db j) x) p nz := by
  have hn : ∀ k, k < p.Z → nul (Function.update m (cellAddr p.db j) x) p k = nul m p k := by
    intro k hk
    unfold nul
    rw [Function.update_of_ne (Ne.symm (h.2.2.2.2 k hk j h1 h2))]
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  refine ⟨a0, a1, ?_, fun k hk => ⟨(a3 k hk).1, by rw [hn k (a3 k hk).1]; exact (a3 k hk).2⟩, a4⟩
  refine a2.trans (le_of_eq ?_)
  unfold nuls
  apply List.countP_congr
  intro k hk
  rw [hn k (List.mem_range.mp hk)]

/-- Fewer known cells, fewer strings. -/
theorem ZN.weaken {m : WMem} {p q : LP} {nz nz' : Nat} (h : ZN m p nz) (hn : nz' ≤ nz) (hb : q.b = p.b) (hl : q.l = p.l) (hdb : q.db = p.db)
    (hdl : q.dl = p.dl) (hi : q.i = p.i) (hZ : q.Z = p.Z) (hx : q.x.toNat ≤ p.x.toNat) : ZN m q nz' := by
  obtain ⟨qx, qi, ql, qb, qdb, qdl, qZ⟩ := q
  subst hb hl hdb hdl hi hZ
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  exact ⟨a0, a1, hx.trans a2, fun k hk => a3 k (by omega), a4⟩

/-- A call c cells further exists: c ≤ Z. -/
theorem ZN.steps_le {m : WMem} {p : LP} {nz c x' : Nat} (h : ZN m p nz) (hx : x' + (c - nz) ≤ p.x.toNat) : c ≤ p.Z := by
  have := h.le
  omega

/-- c cells further: the known ones cost nothing, each of the others costs one string. -/
theorem ZN.steps {m : WMem} : ∀ (c : Nat) {p q : LP} {nz : Nat}, ZN m p nz → q.b = p.b → q.l = p.l → q.db = p.db → q.dl = p.dl →
    q.i.toInt = p.i.toInt + (c : Int) → q.Z + c = p.Z → q.x.toNat + (c - nz) ≤ p.x.toNat → ZN m q (nz - c)
  | 0, p, q, nz, h, hb, hl, hdb, hdl, hi, hZ, hx =>
    h.weaken (by omega) hb hl hdb hdl (BitVec.eq_of_toInt_eq (by omega)) (by omega) (by omega)
  | c + 1, p, q, nz, h, hb, hl, hdb, hdl, hi, hZ, hx => by
    have hiq : (p.i + 1).toInt = p.i.toInt + 1 := by
      have h0 := h.1
      have h1 := h.2.1
      have h2 : p.l.toInt < 2 ^ 63 := BitVec.toInt_lt
      have h3 : p.i.toInt + 1 < 2 ^ 63 := by omega
      rw [BitVec.toInt_add, show (1 : W).toInt = 1 by decide]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rcases Nat.eq_zero_or_pos nz with hz | hz
    · subst hz
      have h1 := h.past_nul (q := ⟨p.x - 1, p.i + 1, p.l, p.b, p.db, p.dl, p.Z - 1⟩) rfl rfl rfl rfl hiq (show p.Z - 1 + 1 = p.Z by omega)
        (show (p.x - 1).toNat + 1 ≤ p.x.toNat by
          have : (p.x - 1).toNat = p.x.toNat - 1 := by
            have := p.x.isLt
            rw [BitVec.toNat_sub, show (1 : W).toNat = 1 by decide]
            omega
          omega)
      have hx1 : (p.x - 1).toNat = p.x.toNat - 1 := by
        have := p.x.isLt
        rw [BitVec.toNat_sub, show (1 : W).toNat = 1 by decide]
        omega
      have := ZN.steps c (q := q) h1 hb hl hdb hdl (by show q.i.toInt = (p.i + 1).toInt + (c : Int); omega) (by show q.Z + c = p.Z - 1; omega)
        (by show q.x.toNat + (c - (0 - 1)) ≤ (p.x - 1).toNat; omega)
      simpa using this
    · have h1 := h.past_byte (q := ⟨p.x, p.i + 1, p.l, p.b, p.db, p.dl, p.Z - 1⟩) hz rfl rfl rfl rfl hiq (show p.Z - 1 + 1 = p.Z by omega)
        (Nat.le_refl _)
      have := ZN.steps c (q := q) h1 hb hl hdb hdl (by show q.i.toInt = (p.i + 1).toInt + (c : Int); omega) (by show q.Z + c = p.Z - 1; omega)
        (by show q.x.toNat + (c - (nz - 1)) ≤ p.x.toNat; omega)
      rwa [show nz - 1 - c = nz - (c + 1) by omega] at this

/-- f says which of the Z cells are `nul`. -/
def ZF (m : WMem) (p : LP) (f : Nat → Bool) : Prop := ∀ k, k < p.Z → nul m p k = f k

theorem ZF.store {m : WMem} {p : LP} {nz : Nat} {f : Nat → Bool} {j x : W} (h : ZF m p f) (hz : ZN m p nz) (h1 : 0 ≤ j.toInt)
    (h2 : j.toInt < p.dl.toInt) : ZF (Function.update m (cellAddr p.db j) x) p f := by
  intro k hk
  rw [← h k hk]
  unfold nul
  rw [Function.update_of_ne (Ne.symm (hz.2.2.2.2 k hk j h1 h2))]

/-! ## A closed memory: "a", NUL, "b", NUL at address 0; and the two premises that cannot go -/

/-- 'a' NUL 'b' NUL, one byte a cell. -/
def ab : WMem := fun a => if a = 0 then 97 else if a = 16 then 98 else 0

/-- The claim at cell i of `ab`: x strings in Z cells, the src capability 4 cells long at 0, no dst capability. -/
def at' (x i : W) (Z : Nat) : LP := ⟨x, i, 4, 0, 0, 0, Z⟩

theorem ab_0 : ZN ab (at' 2 0 4) 1 := by
  refine ⟨by decide, by decide, by decide +kernel, fun k hk => ?_, fun k _ j h1 h2 => ?_⟩
  · obtain rfl : k = 0 := by omega
    exact ⟨by decide, by decide +kernel⟩
  · have h0 : (at' 2 0 4).dl.toInt = 0 := by decide
    omega

/-- The whole walk: past 'a', past its NUL, 'b' is seen not to be one, past 'b', past its NUL. -/
theorem ab_walk : ZN ab (at' 0 4 0) 0 := by
  have h1 : ZN ab (at' 2 1 3) 0 := ab_0.past_byte (by decide) rfl rfl rfl rfl (by decide) rfl (by decide)
  have h2 : ZN ab (at' 1 2 2) 0 := h1.past_nul rfl rfl rfl rfl (by decide) rfl (by decide)
  have h3 : ZN ab (at' 1 2 2) 1 := h2.learn (by decide) (by decide +kernel)
  have h4 : ZN ab (at' 1 3 1) 0 := h3.past_byte (by decide) rfl rfl rfl rfl (by decide) rfl (by decide)
  exact h4.past_nul rfl rfl rfl rfl (by decide) rfl (by decide)

/-- `past_byte` without 1 ≤ nz is false: past the last NUL with x kept. -/
theorem past_byte_needs : ZN ab (at' 1 3 1) 0 ∧ ¬ ZN ab (at' 1 4 0) 0 := by
  refine ⟨?_, fun h => absurd h.le (by decide)⟩
  have h2 : ZN ab (at' 1 2 2) 0 :=
    (ab_0.past_byte (q := at' 2 1 3) (by decide) rfl rfl rfl rfl (by decide) rfl (by decide)).past_nul rfl rfl rfl rfl (by decide) rfl (by decide)
  exact (h2.learn (by decide) (by decide +kernel)).past_byte (by decide) rfl rfl rfl rfl (by decide) rfl (by decide)

/-- `learn` without 1 ≤ x is false: no cell is left, and the one behind them is not a NUL. -/
theorem learn_needs : ZN ab (at' 0 0 0) 0 ∧ nul ab (at' 0 0 0) 0 = false ∧ ¬ ZN ab (at' 0 0 0) 1 := by
  refine ⟨⟨by decide, by decide, by decide, fun k hk => absurd hk (by omega), fun k hk => absurd hk (by simp [at'])⟩, by decide +kernel,
    fun h => absurd h.le (by decide)⟩

end Brownfield.NSZN

#print axioms Brownfield.NSZN.ZN.le
#print axioms Brownfield.NSZN.ZN.past_nul
#print axioms Brownfield.NSZN.ZN.past_byte
#print axioms Brownfield.NSZN.ZN.learn
#print axioms Brownfield.NSZN.ZN.store
#print axioms Brownfield.NSZN.ZN.weaken
#print axioms Brownfield.NSZN.ZN.steps_le
#print axioms Brownfield.NSZN.ZN.steps
#print axioms Brownfield.NSZN.ZF.store
#print axioms Brownfield.NSZN.ab_walk
#print axioms Brownfield.NSZN.past_byte_needs
#print axioms Brownfield.NSZN.learn_needs
