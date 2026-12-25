/-
  STATUS-vir row 805 METHOD S′, probe 5 (declared; NOT of record), after bf-847 withdrew the kernel EVALUATION of the whole's
  sizes (its footprint passed 64 GB). A structural UPPER bound that builds no instruction list:
  - `bytes_le_len`: under ilen ≤ 15 every instruction is at most 15 bytes, so `bytes C l ≤ 15 * l.length`;
  - `evN` and `evalTo_length`: an operand's fetch code has a closed-form length (2 per sliced or immediate word, the arith
    piece, 4 for bnot, the moves of a drop, 3 plus the pad for a tag);
  - `gszB`, `dszB`: `gsz` and `dsz` term for term, each `bytes C X` replaced by `15 *` X's closed-form length;
    `gsz_le`, `dsz_le`: the structural size is at most the bound;
  - the whole at ilen15 and base0: the bytes < 2 ^ 40 through `bytes_allCode` and `gsz_le`, the bound decided by the kernel.
-/
import Brownfield.S2B.X86Wj
import Brownfield.X86Concrete

namespace Brownfield.BB
open VIRC S3

set_option maxRecDepth 100000 in
theorem blen0_le {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (o : X86.Op) : blen0 ilen o ≤ 15 := by
  cases o <;> first
    | exact h _
    | exact (by decide : (6 : Nat) ≤ 15)
    | exact (by decide : (5 : Nat) ≤ 15)
    | exact (by decide : (1 : Nat) ≤ 15)
    | (rename_i t; cases t <;> first | exact h _ | exact (by decide : (5 : Nat) ≤ 15))

theorem AI_size_le {C : Ctx3} (hC : ∀ o, C.ilen o ≤ 15) (i : AI) : AI.size C i ≤ 15 := by
  cases i with
  | op o => exact Nat.max_le.mpr ⟨by omega, blen0_le hC o⟩
  | jccA _ _ => simp [AI.size]
  | jmpA _ => simp [AI.size]
  | callA _ => simp [AI.size]

theorem bytes_le_len {C : Ctx3} (hC : ∀ o, C.ilen o ≤ 15) : ∀ l : List AI, bytes C l ≤ 15 * l.length
  | [] => by simp [bytes_nil]
  | i :: l => by
      rw [bytes_cons, List.length_cons]
      have := AI_size_le hC i
      have := bytes_le_len hC l
      omega

theorem bytes_le_of_len {C : Ctx3} (hC : ∀ o, C.ilen o ≤ 15) {l : List AI} {n : Nat} (h : l.length = n) :
    bytes C l ≤ 15 * n := h ▸ bytes_le_len hC l

theorem len_flatMap2 {α β} (f g : α → β) : ∀ l : List α, (l.flatMap fun j => [f j, g j]).length = 2 * l.length
  | [] => rfl
  | x :: l => by simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, len_flatMap2 f g l] <;> omega

theorem len_flatMap1 {α β} (f : α → β) : ∀ l : List α, (l.flatMap fun j => [f j]).length = l.length
  | [] => rfl
  | x :: l => by simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, len_flatMap1 f l] <;> omega

theorem moves_length (s d : Nat) : ∀ n, (moves s d n).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp only [moves, List.length_append, List.length_cons, List.length_nil, moves_length s d n] <;> omega

/-- The length of `evalTo C t o`, in closed form (no list). -/
def evN (C : Ctx3) : Nat → WOpd → Nat
  | _, .slice _ len => 2 * len
  | _, .imm ws => 2 * ws.length
  | t, .arith op a b => evN C t a + evN C (t + 1) b + (arithCode C t op).length
  | t, .bnot a => evN C t a + 4
  | t, .cat a b => evN C t a + evN C (t + wid a) b
  | t, .take _ a => evN C t a
  | t, .drop n a => evN C t a + 2 * (wid a - n)
  | t, .tag _ pad a => evN C (t + 1) a + 3 + pad

theorem evalTo_length (C : Ctx3) : ∀ (t : Nat) (o : WOpd), (evalTo C t o).length = evN C t o
  | t, .slice off len => by simp only [evalTo, evN, len_flatMap2, List.length_range] <;> omega
  | t, .imm ws => by simp only [evalTo, evN, len_flatMap2, List.length_range] <;> omega
  | t, .arith op a b => by simp only [evalTo, evN, List.length_append, evalTo_length C t a, evalTo_length C (t + 1) b]
  | t, .bnot a => by
      simp only [evalTo, evN, List.length_append, evalTo_length C t a, List.length_cons, List.length_nil] <;> omega
  | t, .cat a b => by simp only [evalTo, evN, List.length_append, evalTo_length C t a, evalTo_length C (t + wid a) b]
  | t, .take n a => by simp only [evalTo, evN, evalTo_length C t a]
  | t, .drop n a => by simp only [evalTo, evN, List.length_append, evalTo_length C t a, moves_length]
  | t, .tag tg pad a => by
      simp only [evalTo, evN, List.length_append, evalTo_length C (t + 1) a, List.length_cons, List.length_nil,
        len_flatMap1, List.length_range] <;> omega

theorem envRoom_length (C : Ctx3) (n : Nat) : (envRoom C n).length = 5 := rfl

theorem prependBuf_length (C : Ctx3) (s n : Nat) : (prependBuf C s n).length = 6 + 2 * n := by
  simp only [prependBuf, List.length_append, envRoom_length, List.length_cons, List.length_nil, len_flatMap2,
    List.length_range] <;> omega

theorem dispatchEntry_length (C : Ctx3) (wx i : Nat) :
    (dispatchEntry C wx i 0).length = 2 + 5 + 1 + 2 * wx + (if C.fix i then 1 else 0) + 1 := by
  unfold dispatchEntry
  cases C.fix i <;> simp [List.length_append, envRoom_length, len_flatMap2] <;> omega

/-- `dsz`, term for term, each `bytes C X` replaced by `15 *` X's length. -/
def dszB (C : Ctx3) (wx : Nat) : Nat → Nat → Nat
  | 0, _ => 5
  | fuel + 1, i => 15 * (2 + 5 + 1 + 2 * wx + (if C.fix i then 1 else 0) + 1) + dszB C wx fuel (i + 1)

theorem dsz_le {C : Ctx3} (hC : ∀ o, C.ilen o ≤ 15) (wx : Nat) : ∀ fuel i, dsz C wx fuel i ≤ dszB C wx fuel i
  | 0, _ => Nat.le_refl _
  | fuel + 1, i => by
      simp only [dsz, dszB]
      exact Nat.add_le_add (bytes_le_of_len hC (dispatchEntry_length C wx i)) (dsz_le hC wx fuel (i + 1))

/-- `gsz`, term for term, each `bytes C X` replaced by `15 *` X's closed-form length (no list of operand code). -/
def gszB (C : Ctx3) : WCode → Nat
  | .ret o => 15 * evN C 0 o + 15 * 2
  | .letE c₁ c₂ => 15 * 6 + 15 + 15 * (1 + (prependLoop C 0).length) + gszB C c₂ + gszB C c₁
  | .load off idx k => 15 * (evN C 0 idx + (ldChk C off).length + 5 + 2) + gszB C k
  | .store off idx v k => 15 * (evN C 0 idx + evN C 1 v + (stChk C off).length + 5 + 5) + gszB C k
  | .app f x => 15 * (evN C (need x) f + evN C 0 x + 2) + dszB C (wid x) C.tblLen 0
  | .ite o c₁ c₂ => 15 * (evN C 0 o + 2) + 15 + gszB C c₁ + 15 * 2 + gszB C c₂
  | .case o n₁ n₂ c₁ c₂ => 15 * (evN C 0 o + 2) + 15 + 15 * (6 + 2 * min n₁ (wid o - 1)) + gszB C c₁ +
      15 * (2 + (6 + 2 * min n₂ (wid o - 1))) + gszB C c₂
  | .mop q os k => 15 * (evN C 0 (catOf os) + (mopCode C q).length + 5 + 2) + gszB C k

theorem gsz_le {C : Ctx3} (hC : ∀ o, C.ilen o ≤ 15) : ∀ c : WCode, gsz C c ≤ gszB C c
  | .ret o => by
      simp only [gsz, gszB]
      exact Nat.add_le_add (bytes_le_of_len hC (evalTo_length C 0 o)) (bytes_le_of_len hC rfl)
  | .letE c₁ c₂ => by
      simp only [gsz, gszB]
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bytes_le_of_len hC rfl) (by omega))
        (bytes_le_of_len hC ?_)) (gsz_le hC c₂)) (gsz_le hC c₁)
      simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  | .load off idx k => by
      simp only [gsz, gszB]
      refine Nat.add_le_add (bytes_le_of_len hC ?_) (gsz_le hC k)
      simp only [List.length_append, evalTo_length, envRoom_length, List.length_cons, List.length_nil] <;> omega
  | .store off idx v k => by
      simp only [gsz, gszB]
      refine Nat.add_le_add (bytes_le_of_len hC ?_) (gsz_le hC k)
      simp only [List.length_append, evalTo_length, envRoom_length, List.length_cons, List.length_nil] <;> omega
  | .app f x => by
      simp only [gsz, gszB]
      refine Nat.add_le_add (bytes_le_of_len hC ?_) (dsz_le hC _ _ _)
      simp only [List.length_append, evalTo_length, List.length_cons, List.length_nil] <;> omega
  | .ite o c₁ c₂ => by
      simp only [gsz, gszB]
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bytes_le_of_len hC ?_) (by omega))
        (gsz_le hC c₁)) (bytes_le_of_len hC rfl)) (gsz_le hC c₂)
      simp only [List.length_append, evalTo_length, List.length_cons, List.length_nil] <;> omega
  | .case o n₁ n₂ c₁ c₂ => by
      simp only [gsz, gszB]
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (bytes_le_of_len hC ?_) (by omega)) (bytes_le_of_len hC (prependBuf_length C 1 _))) (gsz_le hC c₁))
        (bytes_le_of_len hC ?_)) (gsz_le hC c₂)
      · simp only [List.length_append, evalTo_length, List.length_cons, List.length_nil] <;> omega
      · simp only [List.length_append, prependBuf_length, List.length_cons, List.length_nil] <;> omega
  | .mop q os k => by
      simp only [gsz, gszB]
      refine Nat.add_le_add (bytes_le_of_len hC ?_) (gsz_le hC k)
      simp only [mopPre, evalArgs, List.length_append, evalTo_length, envRoom_length, List.length_cons, List.length_nil] <;> omega

theorem sum_map_le {α} (f g : α → Nat) (h : ∀ x, f x ≤ g x) : ∀ l : List α, (l.map f).sum ≤ (l.map g).sum
  | [] => Nat.le_refl _
  | x :: l => by simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h x) (sum_map_le f g h l)

/-- S1 (generic; bf-843's statement and proof). -/
theorem bytes_allCode (C : Ctx3) (tbl : VIRC.Table) (main : VIRC.WCode) :
    bytes C (allCode C tbl main) =
      bytes C (entryStub (mainAddr C) ++ exitCode stFault ++ exitCode stOvf ++ exitCode stRes)
      + gsz C main + (tbl.zipIdx.map fun p => gsz C p.1.2).sum := by
  simp only [allCode, bytes_append, bytes_gen, bytes_flatMap]

/-- **bytes_allCode_le.** A whole program's code bytes are at most its prologue's plus the structural BOUNDS (generic). -/
theorem bytes_allCode_le {C : Ctx3} (hC : ∀ o, C.ilen o ≤ 15) (tbl : VIRC.Table) (main : VIRC.WCode) :
    bytes C (allCode C tbl main) ≤
      bytes C (entryStub (mainAddr C) ++ exitCode stFault ++ exitCode stOvf ++ exitCode stRes)
      + gszB C main + (tbl.zipIdx.map fun p => gszB C p.1.2).sum := by
  rw [bytes_allCode]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (gsz_le hC main))
    (sum_map_le (fun p : (Bool × VIRC.WCode) × Nat => gsz C p.1.2) (fun p => gszB C p.1.2) (fun p => gsz_le hC p.1.2) _)

end Brownfield.BB

namespace Brownfield.BBW
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BX Brownfield.BB

def CWj : S3.Ctx3 :=
  S3.ctxOfU ilen15 (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2 (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1 base0

theorem hCWj : ∀ o, CWj.ilen o ≤ 15 := fun _ => Nat.le_refl _

set_option profiler true in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The bound, decided by the kernel: arithmetic over the word program, no instruction list. -/
theorem boundWj_lt :
    S3.bytes CWj (S3.entryStub (S3.mainAddr CWj) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes)
      + gszB CWj (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1
      + ((lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2.zipIdx.map fun p => gszB CWj p.1.2).sum < 2 ^ 40 := by
  decide +kernel

/-- The whole's code bytes are under 2 ^ 40 (S3's first fact, by S′). -/
theorem bytesWj_lt : S3.bytes CWj (S3.allCode CWj (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2
    (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1) < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (bytes_allCode_le hCWj _ _) boundWj_lt

end Brownfield.BBW

#print axioms Brownfield.BB.gsz_le
#print axioms Brownfield.BB.bytes_allCode_le
#print axioms Brownfield.BBW.bytesWj_lt
