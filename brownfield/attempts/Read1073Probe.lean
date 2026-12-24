/-
  row 1073: the non-author read of rows 1071 and 1072. Written before its build. Nothing imports this file.
  What the read asks of the statements, put as theorems:
  1. `len_le`: where the old loop has a text for K arguments, the fixed loop's text for them is no longer. Each hit of the bug makes the old text one byte shorter and lets it take one argument more, which has a byte at least.
  2. `p1_safe_p2_answers`: so with a `size` that is the buffer's, on every store on which the old loop is safe BOTH return `user_args`, and the "same answer" of `p1_p2_same_iff` is never what fails: the two differ in the cells alone. `null_only_for_faults`: where the fixed loop
     returns NULL, the old one faults. Nothing is asked of the arguments: a safe run of the old loop has them.
  3. `p2_callers_size_runs`: `p2_callers_size` is a `Triple`, which does not say that the run comes to its end. This says so.
  4. `p2_safe_iff_frame`: the exact domain whatever else the store holds, as row 1062 had it for the old loop.
  5. `both_k1`: a closed call on which the old loop is safe and hits the bug: both return `user_args`, with other cells. The published files have no closed instance of `p1_p2_same_iff` or `p1_safe_p2_safe`.
  6. `prog_same`: the program that s4/EmitSudo.lean prints as `orig` is the program of `p1_ran`, as a theorem. EmitSudo.lean's text from `low` to `ilen` is copied by a script, in its own namespace and under its own `open` line.
  PREDICTED: all are provable from what the files export, with no block run again.
-/
import Brownfield.SudoP2Exact
import Brownfield.S2B.RanUp
import Brownfield.S2B.X86Uv
import Brownfield.S2B.X86Up
import Brownfield.S2B.X86OutUj

namespace Brownfield.R1073
open VIRC VIRL1 VIRL2 Brownfield
open Brownfield.SU (bsR isSp put vT vF PostV)
open Brownfield.SD (Seg joinS eUnescPacked)
open Brownfield.SP1 (p1Out p1Out_nil p1Out_nul p1Out_keep p1Out_sp p1Out_esc p1Out_count map_some eUnescPackedP1 p1_runs p1_safe_iff stuck_unique endOf k_ne)
open Brownfield.SP2 (p2Out p2Out_zero p2Out_nul p2Out_keep p2Out_bs_nul p2Out_sp p2Out_esc p2Out_done out1 join_text joinS_length Safe safe_fits vOut hOut p2_runs p2_claim p2_fault)

/-! ## 1. The fixed loop's text is no longer than the old one's -/

theorem len_le : ∀ (l : List Nat) (k j : Nat) (S : List Nat), p1Out l (k + j) = some S → (p2Out l k).1.length + j ≤ S.length
  | l, 0, j, S, h => by
    have i := (p1Out_count _ _ _ h).2
    rw [p2Out_zero]
    exact i
  | [], k + 1, j, S, h => by
    rw [show k + 1 + j = (k + j) + 1 by omega, p1Out_nil] at h
    cases h
  | [b], k + 1, j, S, h => by
    rw [show k + 1 + j = (k + j) + 1 by omega] at h
    simp only [p1Out] at h
    split at h
    · next hb =>
      obtain ⟨rfl, hkj⟩ := hb
      obtain rfl := Option.some.inj h
      obtain rfl : k = 0 := by omega
      obtain rfl : j = 0 := by omega
      rw [p2Out_nul, p2Out_zero]
      exact Nat.le_refl 1
    · cases h
  | b :: c :: r, k + 1, j, S, h => by
    rw [show k + 1 + j = (k + j) + 1 by omega] at h
    by_cases h0 : b = 0
    · subst h0
      rw [p1Out_nul] at h
      obtain ⟨s, h', rfl⟩ := map_some h
      have i := len_le (c :: r) k j s h'
      rw [p2Out_nul]
      show (p2Out (c :: r) k).1.length + 1 + j ≤ s.length + 1
      omega
    · by_cases h9 : b = 92
      · subst h9
        cases hs : isSp c with
        | true =>
          rw [p1Out_sp hs] at h
          obtain ⟨s, h', rfl⟩ := map_some h
          rw [show k + j + 1 = k + 1 + j by omega] at h'
          have i := len_le (c :: r) (k + 1) j s h'
          rw [p2Out_sp hs]
          show (p2Out (c :: r) (k + 1)).1.length + 1 + j ≤ s.length + 1
          omega
        | false =>
          rw [p1Out_esc hs] at h
          obtain ⟨s, h', rfl⟩ := map_some h
          by_cases hz : c = 0
          · rw [show k + j + 1 = k + (j + 1) by omega] at h'
            have i := len_le r k (j + 1) s h'
            rw [p2Out_bs_nul hz, hz, p2Out_nul]
            show (p2Out r k).1.length + 1 + 1 + j ≤ s.length + 1
            omega
          · rw [show k + j + 1 = k + 1 + j by omega] at h'
            have i := len_le r (k + 1) j s h'
            rw [p2Out_esc hz hs]
            show (p2Out r (k + 1)).1.length + 1 + j ≤ s.length + 1
            omega
      · rw [p1Out_keep h0 h9] at h
        obtain ⟨s, h', rfl⟩ := map_some h
        rw [show k + j + 1 = k + 1 + j by omega] at h'
        have i := len_le (c :: r) (k + 1) j s h'
        rw [p2Out_keep h0 h9]
        show (p2Out (c :: r) (k + 1)).1.length + 1 + j ≤ s.length + 1
        omega

/-! ## 2. Where the old loop is safe, the fixed one does not return NULL -/

section
variable (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
  (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ)
include hk hσ hw

/-- **Both return `user_args`.** The fixed loop's cells are its own text, its last byte made a NUL. -/
theorem p1_safe_p2_answers (hsz : (BitVec.ofInt 64 size).toNat = Lu) (h : ∀ c, Steps₂ (eUnescPackedP1 ua size fr k, σ) c → ¬ Faults c) :
    ∃ a₁ σ₁ a₂ σ₂, Steps₂ (eUnescPackedP1 ua size fr k, σ) (.ret a₁, σ₁) ∧ Steps₂ (eUnescPacked ua size fr k, σ) (.ret a₂, σ₂) ∧ Atom.eval a₁ = some vT ∧ Atom.eval a₂ = some vT ∧
      (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua ((p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1.dropLast ++ [0]) fu)) σ₂ := by
  obtain ⟨S, hS, hL⟩ := (p1_safe_iff ua fr size k Lu Lf fu ff hk σ hσ hw).1 h
  obtain ⟨-, a₁, σ₁, hs1, hv1, -⟩ := p1_runs ua fr size k Lu Lf fu ff hk σ hσ hw S hS hL
  have hl := len_le (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat 0 S hS
  have hd : (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).2 = true := (p2Out_done _ _).2 (p1Out_count _ _ _ hS).1
  have hfit : (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).2 = true ∧ (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1.length ≤ (BitVec.ofInt 64 size).toNat := ⟨hd, by omega⟩
  obtain ⟨-, a₂, σ₂, hs2, hv2, hr2⟩ := p2_runs ua fr size k Lu Lf fu ff hk σ hσ hw (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1 (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).2 rfl
    ((safe_fits (by omega)).2 (.inl hd))
  rw [vOut, if_pos hfit] at hv2
  rw [hOut, if_pos hfit] at hr2
  exact ⟨a₁, σ₁, a₂, σ₂, hs1, hs2, hv1, hv2, hr2⟩

/-- **The fixed loop returns NULL only where the old one runs into a fault,** if `size` is the buffer's. -/
theorem null_only_for_faults (hsz : (BitVec.ofInt 64 size).toNat = Lu) {a : Atom₂} {σ₂ : Store} (hs : Steps₂ (eUnescPacked ua size fr k, σ) (.ret a, σ₂)) (hv : Atom.eval a = some vF) :
    ¬ ∀ c, Steps₂ (eUnescPackedP1 ua size fr k, σ) c → ¬ Faults c := by
  intro h
  obtain ⟨-, -, a₂, σ', -, hs2, -, hv2, -⟩ := p1_safe_p2_answers ua fr size k Lu Lf fu ff hk σ hσ hw hsz h
  have e := stuck_unique hs hs2 (fun _ hz => step₂_ret_none hz) (fun _ hz => step₂_ret_none hz)
  cases e
  rw [hv] at hv2
  simp [vT, vF] at hv2

end

/-! ## 3. The caller's `size`, with the end of the run -/

theorem p2_callers_size_runs (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hcall : endOf 0 zs ≤ ((BitVec.ofInt 64 size).toNat : Int)) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ []) (hseg : Seg fr Lf ff 0 zs)
    (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ) :
    (∀ c, Steps₂ (eUnescPacked ua size fr k, σ) c → ¬ Faults c) ∧
    ∃ a σ', Steps₂ (eUnescPacked ua size fr k, σ) (.ret a, σ') ∧ Atom.eval a = some vT ∧ (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) σ' := by
  have hl : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat := by
    have i := joinS_length fr Lf ff zs 0 hseg
    omega
  obtain ⟨h1, a, σ', hs, hv, hr⟩ := p2_runs ua fr size k Lu Lf fu ff (k_ne k zs hk hne) σ hσ hw (joinS fr ff 0 zs) true (by rw [hk]; exact join_text fr Lf ff zs 0 hseg) ((safe_fits hsz).2 (.inl rfl))
  rw [vOut, if_pos ⟨rfl, hl⟩] at hv
  rw [hOut, if_pos ⟨rfl, hl⟩] at hr
  exact ⟨h1, a, σ', hs, hv, hr⟩

/-! ## 4. With a frame -/

theorem p2_safe_iff_frame (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (σ σf : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hw : Store.WF (σ ⊎ σf)) :
    (∀ c, Steps₂ (eUnescPacked ua size fr k, σ ⊎ σf) c → ¬ Faults c) ↔
      Safe (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1 (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).2 (BitVec.ofInt 64 size).toNat Lu := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, h1, h2⟩ := p2_fault (ua := ua) (size := size) (fu := fu) hk rfl hn σ σf hσ hd hw
    exact h c h1 (TF.loadOut_faults h2)
  · intro hs
    exact (p2_claim (ua := ua) (size := size) (fu := fu) hk rfl hs σ σf hσ hd hw).1

/-! ## 5. A closed call on which both are safe and the bug is hit -/

section
open Brownfield.SR (wst byteF)
open Brownfield.SRD (bV1 LuV1 preV1)

/-- `from` is `\` NUL `x` NUL, k = 1, `size` 4 and four cells. The old loop leaves NUL `x` NUL, the fixed one `\` NUL; both answer `user_args`. -/
theorem both_k1 :
    (∃ a σ', Steps₂ (eUnescPackedP1 bV1.length LuV1 0 1, wst bV1 LuV1) (.ret a, σ') ∧ Atom.eval a = some vT ∧
      (RegionAt 0 bV1.length (byteF bV1) ∗ RegionAt bV1.length LuV1 (put bV1.length [0, 120, 0] (fun _ => 0))) σ') ∧
    ∃ a σ', Steps₂ (eUnescPacked bV1.length LuV1 0 1, wst bV1 LuV1) (.ret a, σ') ∧ Atom.eval a = some vT ∧
      (RegionAt 0 bV1.length (byteF bV1) ∗ RegionAt bV1.length LuV1 (put bV1.length [92, 0] (fun _ => 0))) σ' :=
  ⟨(p1_runs bV1.length 0 LuV1 1 LuV1 bV1.length (fun _ => 0) (byteF bV1) (by decide) _ preV1.1 preV1.2 [0, 120, 32] (by decide +kernel) (by decide)).2,
    (p2_runs bV1.length 0 LuV1 1 LuV1 bV1.length (fun _ => 0) (byteF bV1) (by decide) _ preV1.1 preV1.2 [92, 32] true (by decide +kernel) (.inl ⟨rfl, by decide⟩)).2⟩

end

end Brownfield.R1073

/-! ## 6. The program that was printed. EmitSudo.lean's text, copied by a script. -/

section
open VIRC VIRL1 VIRL2 X86 S3 Brownfield.S2BS Brownfield.S2BE

namespace S4B

/-- The word program at (size, k). -/
def low (which : String) (size k : Int) :=
  if which == "fixed" then lower2T Γu (eTyU size k) [] else if which == "fixedj" then lower2T Γuj (eTyUj size k) [] else lower2T Γp (eTyUp size k) []
def base : W := 0x200000000000

def rg (r : GPR) : String := ((toString (repr r)).splitOn ".").getLastD "?"

def scaleN : Scale → Nat | .s1 => 1 | .s2 => 2 | .s4 => 4 | .s8 => 8

/-- `base + index*scale + disp`, the displacement signed. -/
def eaT (e : Ea) : String :=
  let parts := (match e.base with | some b => [rg b] | none => []) ++
    (match e.index with | some i => [s!"{rg i}*{scaleN e.scale}"] | none => [])
  let d := e.disp.toInt
  let ds := if d < 0 then s!" - {-d}" else s!" + {d}"
  if e.ripRel || e.seg.isSome then "?" else s!"[{" + ".intercalate parts}{ds}]"

def opT : Operand → String
  | .reg r false => rg r
  | .reg _ true => "?"
  | .mem e => "qword ptr " ++ eaT e
  | .imm v => toString v.toInt

def binT : BinKind → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor" | .cmp => "cmp" | .test => "test" | _ => "?"

def shT : ShiftKind → String | .shl => "shl" | .shr => "shr" | .sar => "sar"

def ccT (c : Cc) : String := ((toString (repr c)).splitOn ".").getLastD "?"

def low8 : GPR → String | .rax => "al" | .rcx => "cl" | .rdx => "dl" | .rbx => "bl" | _ => "?"

/-- Assembler text (Intel syntax). `?` marks a form this printer does not know; the assembler refuses it. -/
def text : X86.Op → String
  | .mov .q (.reg .rax false) (.imm v) => s!"movabs rax, {v.toInt}"
  | .mov .q d s => s!"mov {opT d}, {opT s}"
  | .bin k .q d s => s!"{binT k} {opT d}, {opT s}"
  | .shift k .q d .cl => s!"{shT k} {opT d}, cl"
  | .shift k .q d (.imm8 v) => s!"{shT k} {opT d}, {v.toNat}"
  | .setcc c (.reg r false) => s!"set{ccT c} {low8 r}"
  | .lea .q d e => s!"lea {rg d}, {eaT e}"
  | .push .q s => s!"push {opT s}"
  | .pop .q d => s!"pop {opT d}"
  | .ret => "ret"
  | .jcc c d => s!"!jcc {ccT c} {d.toInt}"
  | .jmp (.rel d) => s!"!jmp {d.toInt}"
  | .call (.rel d) => s!"!call {d.toInt}"
  | _ => "?"

/-! The lengths that clang's encoding has, worked out here: a look-up by text, as EmitCrc.lean has it, takes most of the run's time on 58,477 instructions.
    asm.py compares every one of them with the bytes that clang gives. -/

def i8 (v : BitVec 64) : Bool := -128 ≤ v.toInt && v.toInt ≤ 127
def i32 (v : BitVec 64) : Bool := -2147483648 ≤ v.toInt && v.toInt ≤ 2147483647

/-- ModRM, SIB and displacement. -/
def eaLen (e : Ea) : Nat :=
  match e.base with
  | none => 6
  | some b => 1 + (if e.index.isSome || b = .rsp || b = .r12 then 1 else 0) +
      (if e.disp = 0 && b ≠ .rbp && b ≠ .r13 then 0 else if i8 e.disp then 1 else 4)

def hi (r : GPR) : Bool := [GPR.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].contains r

def ilen : X86.Op → Nat
  | .mov .q (.reg .rax false) (.imm _) => 10
  | .mov .q (.reg _ _) (.imm v) => if i32 v then 7 else 10
  | .mov .q (.reg _ _) (.reg _ _) => 3
  | .mov .q (.reg _ _) (.mem e) | .mov .q (.mem e) (.reg _ _) => 2 + eaLen e
  | .bin _ .q (.reg _ _) (.reg _ _) => 3
  | .bin _ .q (.reg r _) (.imm v) => if i8 v then 4 else if r = .rax then 6 else 7
  | .shift _ .q _ .cl => 3
  | .shift _ .q _ (.imm8 v) => if v = 1 then 3 else 4
  | .setcc _ _ => 3
  | .lea .q _ e => 2 + eaLen e
  | .push .q (.reg r _) | .pop .q (.reg r _) => if hi r then 2 else 1
  | .ret => 1
  | .jcc _ _ => 6
  | .jmp _ | .call _ => 5
  | _ => 1

end S4B
end

namespace Brownfield.R1073
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE
open Brownfield

theorem low_orig (size k : Int) : S4B.low "orig" size k = lower2T Γp (eTyUp size k) [] := by
  unfold S4B.low
  rw [if_neg (by decide), if_neg (by decide)]

theorem ilen_same : S4B.ilen = Brownfield.S2BRan.S4.ilen := rfl

/-- **What EmitSudo.lean prints as `orig` is the program of `p1_ran`,** at every `size` and k. (`prog` there is this left side, with `chk` false.) -/
theorem prog_same (size k : Int) : S3.lower3B false S4B.ilen (S4B.low "orig" size k).2 (S4B.low "orig" size k).1 S4B.base = Brownfield.S2BRan.PR Brownfield.S2BRan.S4.ilen size k := by
  rw [low_orig, ilen_same]
  rfl

end Brownfield.R1073

#print axioms Brownfield.R1073.len_le
#print axioms Brownfield.R1073.p1_safe_p2_answers
#print axioms Brownfield.R1073.null_only_for_faults
#print axioms Brownfield.R1073.p2_callers_size_runs
#print axioms Brownfield.R1073.p2_safe_iff_frame
#print axioms Brownfield.R1073.both_k1
#print axioms Brownfield.R1073.prog_same
