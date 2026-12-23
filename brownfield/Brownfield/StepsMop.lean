/-
  STATUS-vir row 992 (PREDICTIONS-STEPS-CRC32), step 1: the machine steps of the fixed-width operations. GENERIC: names no program.
  s3/S3/SimMop.lean and SimChk.lean prove, for each operation q, the contract `OpSim C p q`: from any state whose operands are in place the machine
  reaches the end of q's code with q's answer, or FAULT, "after some number of steps". The number is not in the statement. Here it is, with no
  lemma of those files repeated:
  - the contract holds for EVERY program p. Take p to be q's own code and nothing else (`asm C pc l`);
  - a run that leaves that code stops, and the contract's final state has not stopped, so the run ended where it left the code;
  - the code has no backward jump, so until then it took at most one step for each instruction (`block_bound`);
  - the same run is a run of the whole program (`runP_sub`).
  So the number is at most the length of q's code: `opSimN_of`.
-/
import S3.SimChk
import S3.Place3
import K7.TimeSim

namespace Brownfield.NS
open VIRC S3 X86 K7

/-! ## Code with no backward jump -/

/-- Operations after which the model has stopped or stands at the next instruction. -/
def fwdOp : X86.Op → Bool
  | .mov _ _ _ | .bin _ _ _ _ | .un _ _ _ | .shift _ _ _ _ | .setcc _ _ | .cext _ | .muldiv _ _ _ | .imulr _ _ _ _ => true
  | _ => false

theorem halt_stop (s : Cpu) (e : MsErr) : (s.halt e).stopped = true := by
  unfold Cpu.halt Cpu.stopped; cases h : s.ms <;> simp [h]

theorem fwd_step {o : X86.Op} (h : fwdOp o = true) (n : Nat) (s : Cpu) :
    (step ⟨o, n⟩ s).stopped = true ∨ (step ⟨o, n⟩ s).rip = s.rip + BitVec.ofNat 64 n := by
  unfold step
  split
  · left; assumption
  · split
    · left; exact halt_stop _ _
    · cases o <;> simp only [fwdOp, Bool.false_eq_true] at h <;> dsimp only <;> (repeat' split) <;>
        first | (right; rfl) | (left; exact halt_stop _ _)

theorem jcc_step (c : Cc) (a : W) (s : Cpu) :
    (step ⟨.jcc c (a - (s.rip + 6)), 6⟩ s).stopped = true ∨ (step ⟨.jcc c (a - (s.rip + 6)), 6⟩ s).rip = s.rip + BitVec.ofNat 64 6 ∨
      (step ⟨.jcc c (a - (s.rip + 6)), 6⟩ s).rip = a := by
  have e : s.rip + BitVec.ofNat 64 6 + (a - (s.rip + 6)) = a := by bv_omega
  unfold step
  split
  · left; assumption
  · split
    · left; exact halt_stop _ _
    · dsimp only
      split
      · unfold Cpu.setRipChecked
        split
        · right; right; exact e
        · left; exact halt_stop _ _
      · right; left; rfl

/-- The instruction goes to the next one, or jumps to F. -/
def fwdAI (F : W) : AI → Prop
  | .op o => fwdOp o = true
  | .jccA _ a => a = F
  | _ => False

theorem fwdAI_step {C : Ctx3} {F : W} {i : AI} (h : fwdAI F i) (s : Cpu) :
    (step (i.toInstr C s.rip) s).stopped = true ∨ (step (i.toInstr C s.rip) s).rip = s.rip + BitVec.ofNat 64 (i.size C) ∨
      (step (i.toInstr C s.rip) s).rip = F := by
  cases i with
  | op o => rcases fwd_step (o := o) h (blen C.ilen o) s with h | h <;> [exact .inl h; exact .inr (.inl h)]
  | jccA c a => obtain rfl : a = F := h; exact jcc_step c a s
  | jmpA a => exact h.elim
  | callA a => exact h.elim

/-! ## The program that is one block -/

theorem runP_stuck {p : Program} {s : Cpu} {n : Nat} (h : p.at? s.rip = none) (hr : (runP p n s).stopped = false) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have hs : (stepP p s).stopped = true := by
      unfold stepP
      split
      · assumption
      · rw [h]; exact halt_stop _ _
    rw [runP_succ, runP_stopped _ _ _ hs, hs] at hr; cases hr

/-- A run in a part of a program is a run of the program, as long as it has not stopped. -/
theorem runP_sub {p p' : Program} (h : ∀ a i, p'.at? a = some i → p.at? a = some i) :
    ∀ (n : Nat) (s : Cpu), (runP p' n s).stopped = false → runP p n s = runP p' n s := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hr
    cases ha : p'.at? s.rip with
    | none => exact absurd (runP_stuck ha hr) (by omega)
    | some i =>
      have e : stepP p s = stepP p' s := by unfold stepP; rw [ha, h _ _ ha]
      rw [runP_succ] at hr ⊢
      rw [runP_succ, e]; exact ih _ hr

theorem at?_asm {C : Ctx3} {pc a : W} {l : List AI} {i : Instr} (h : ({ code := asm C pc l } : Program).at? a = some i) :
    ∃ j, ∃ hj : j < l.length, a = addrAt C pc l j ∧ i = l[j].toInstr C (addrAt C pc l j) := by
  have hm : (a, i) ∈ asm C pc l := at?_mem_at h
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
  rw [asm_length] at hj
  rw [asm_getElem C pc l j hj] at he
  exact ⟨j, hj, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem addrAt_succ {C : Ctx3} {pc : W} {l : List AI} {j : Nat} (hj : j < l.length) :
    addrAt C pc l (j + 1) = addrAt C pc l j + BitVec.ofNat 64 (l[j].size C) := by
  simp only [addrAt, List.take_succ_eq_append_getElem hj, bytes_append, bytes_cons, bytes_nil, Nat.add_zero, ofNat_add64, BitVec.add_assoc]

theorem addrAt_ne {C : Ctx3} (hC : ∀ o, 1 ≤ C.ilen o) {pc : W} {l : List AI} (hb : bytes C l < 2 ^ 64) {j k : Nat} (hjk : j < k)
    (hk : k ≤ l.length) : addrAt C pc l j ≠ addrAt C pc l k := by
  intro he
  have hlt := bytes_take_lt hC l j k hjk hk
  have hle := bytes_take_le C l k
  have := congrArg BitVec.toNat he
  simp only [addrAt, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have hp := pc.isLt
  omega

/-- **block_bound.** In a program that is one block with no backward jump, a run that has not stopped took at most one step for each
    instruction that was ahead of it. -/
theorem block_bound {C : Ctx3} (hC : ∀ o, 1 ≤ C.ilen o) {F pc : W} {l : List AI} (hl : ∀ i ∈ l, fwdAI F i) (hb : bytes C l < 2 ^ 64)
    (hF : ∀ j, j < l.length → addrAt C pc l j ≠ F) :
    ∀ (n j : Nat) (s : Cpu), j ≤ l.length → s.rip = addrAt C pc l j → (runP { code := asm C pc l } n s).stopped = false →
      n ≤ l.length - j := by
  intro n
  induction n with
  | zero => intro j s _ _ _; omega
  | succ n ih =>
    intro j s hj hrip hr
    have hs : s.stopped = false := by
      cases h : s.stopped with
      | false => rfl
      | true => rw [runP_stopped _ _ _ h, h] at hr; cases hr
    rcases Nat.lt_or_ge j l.length with hlt | hge
    · have hat := codeAt_asm hC pc l hb j hlt
      rw [← hrip] at hat
      rw [runP_succ, stepP_of_at hs hat] at hr
      rcases fwdAI_step (C := C) (hl _ (List.getElem_mem hlt)) s with h | h | h
      · rw [runP_stopped _ _ _ h, h] at hr; cases hr
      · have := ih (j + 1) _ hlt (by rw [h, hrip, addrAt_succ hlt]) hr
        omega
      · have hn : ({ code := asm C pc l } : Program).at? (step (l[j].toInstr C s.rip) s).rip = none := by
          rw [h]
          cases ha : ({ code := asm C pc l } : Program).at? F with
          | none => rfl
          | some i => obtain ⟨k, hk, he, -⟩ := at?_asm ha; exact absurd he.symm (hF k hk)
        have := runP_stuck hn hr
        omega
    · obtain rfl : j = l.length := by omega
      have hn : ({ code := asm C pc l } : Program).at? s.rip = none := by
        rw [hrip]
        cases ha : ({ code := asm C pc l } : Program).at? (addrAt C pc l l.length) with
        | none => rfl
        | some i => obtain ⟨k, hk, he, -⟩ := at?_asm ha; exact absurd he.symm (addrAt_ne hC hb hk (le_refl _))
      exact absurd (runP_stuck hn hr) (by omega)

/-! ## The operations' code -/

/-- `mov rax, imm`, the first instruction of the code at FAULT. -/
def raxImm : AI → Bool
  | .op (.mov _ (.reg .rax _) (.imm _)) => true
  | _ => false

/-- An operation's code goes forward or to FAULT, and never loads a constant into rax. -/
theorem mop_fwd (C : Ctx3) (q : VIRL2.MOp) : ∀ i ∈ mopCode C q, fwdAI C.fault i ∧ raxImm i = false := by
  have hzx : ∀ w, ∀ i ∈ zx w, fwdAI C.fault i ∧ raxImm i = false := by
    intro w i hi; unfold zx at hi; split at hi <;> simp [movi] at hi
    rcases hi with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hsx : ∀ w r, ∀ i ∈ sx w r, fwdAI C.fault i ∧ raxImm i = false := by
    intro w r i hi; unfold sx at hi; split at hi <;> simp at hi
    rcases hi with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hap : ∀ {a b : List AI}, (∀ i ∈ a, fwdAI C.fault i ∧ raxImm i = false) → (∀ i ∈ b, fwdAI C.fault i ∧ raxImm i = false) →
      ∀ i ∈ a ++ b, fwdAI C.fault i ∧ raxImm i = false :=
    fun h1 h2 i hi => (List.mem_append.mp hi).elim (h1 i) (h2 i)
  have hdc : ∀ i ∈ ldDC, fwdAI C.fault i ∧ raxImm i = false := by
    intro i hi; simp [ldDC, ld, memAt] at hi; rcases hi with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hac : ∀ i ∈ ldAC, fwdAI C.fault i ∧ raxImm i = false := by
    intro i hi; simp [ldAC, ld, memAt] at hi; rcases hi with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hgd : ∀ w, ∀ i ∈ shGuard C w, fwdAI C.fault i ∧ raxImm i = false := by
    intro w i hi; simp [shGuard] at hi; rcases hi with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hfit : ∀ w, ∀ i ∈ nuwFit C w, fwdAI C.fault i ∧ raxImm i = false := by
    intro w i hi; simp [nuwFit, movr] at hi; rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hdiv : ∀ i ∈ divPre C, fwdAI C.fault i ∧ raxImm i = false := by
    intro i hi; simp [divPre, movi] at hi; rcases hi with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hsd : ∀ w, ∀ i ∈ sdivPre C w, fwdAI C.fault i ∧ raxImm i = false := by
    intro w
    refine hap (hap (hap hac (hsx w _)) (hsx w _)) ?_
    intro i hi; simp [sdivGuard, movi] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hbin : ∀ o, fwdAI C.fault (.op (binOp o)) ∧ raxImm (.op (binOp o)) = false := by intro o; cases o <;> exact ⟨rfl, rfl⟩
  have hun : ∀ o, fwdAI C.fault (.op (unOp o)) ∧ raxImm (.op (unOp o)) = false := by intro o; cases o <;> exact ⟨rfl, rfl⟩
  have h1 : ∀ {x : AI}, fwdAI C.fault x ∧ raxImm x = false → ∀ i ∈ [x], fwdAI C.fault i ∧ raxImm i = false := by
    intro x hx i hi; obtain rfl := List.mem_singleton.mp hi; exact hx
  have hcons : ∀ {x : AI} {l : List AI}, fwdAI C.fault x ∧ raxImm x = false → (∀ i ∈ l, fwdAI C.fault i ∧ raxImm i = false) →
      ∀ i ∈ x :: l, fwdAI C.fault i ∧ raxImm i = false :=
    fun hx hl i hi => (List.mem_cons.mp hi).elim (fun h => h ▸ hx) (hl i)
  have h0 : ∀ i ∈ ([] : List AI), fwdAI C.fault i ∧ raxImm i = false := fun i hi => absurd hi (by simp)
  have hnsw : ∀ o w, ∀ i ∈ nswCode C o w, fwdAI C.fault i ∧ raxImm i = false := by
    intro o w
    unfold nswCode
    split
    · exact hap (hap (hap (hap (hap (hap hdc (hsx w _)) (hsx w _)) (hcons (hbin o) (h1 ⟨rfl, rfl⟩))) (hsx w _))
        (hcons ⟨rfl, rfl⟩ (h1 ⟨rfl, rfl⟩))) (hzx w)
    · exact hap hdc (hcons (hbin o) (h1 ⟨rfl, rfl⟩))
  cases q with
  | bin o w => exact hap (hap hdc (h1 (hbin o))) (hzx w)
  | un o w => exact hap (hcons ⟨rfl, rfl⟩ (h1 (hun o))) (hzx w)
  | cmp o w =>
    refine hap (hap (hap (h1 ⟨rfl, rfl⟩) hac) ?_) (hcons ⟨rfl, rfl⟩ (h1 ⟨rfl, rfl⟩))
    split
    · exact hap (hsx w _) (hsx w _)
    · exact h0
  | zext p => exact h1 ⟨rfl, rfl⟩
  | sext p => exact hap (hap (h1 ⟨rfl, rfl⟩) (hsx _ _)) (hzx _)
  | trunc p => exact hap (h1 ⟨rfl, rfl⟩) (hzx _)
  | ofInt w => exact hap (h1 ⟨rfl, rfl⟩) (hzx _)
  | toIntS w => exact hap (h1 ⟨rfl, rfl⟩) (hsx _ _)
  | toIntU v => exact h1 ⟨rfl, rfl⟩
  | chk o w =>
    cases o with
    | shl => exact hap (hap (hap hdc (hgd w)) (h1 ⟨rfl, rfl⟩)) (hzx w)
    | lshr => exact hap (hap (hap hdc (hgd w)) (h1 ⟨rfl, rfl⟩)) (hzx w)
    | ashr => exact hap (hap (hap (hap hdc (hgd w)) (hsx w _)) (h1 ⟨rfl, rfl⟩)) (hzx w)
    | udiv => exact hap (hap hac hdiv) (h1 ⟨rfl, rfl⟩)
    | urem => exact hap hac hdiv
    | sdiv => exact hap (hap (hsd w) (hcons ⟨rfl, rfl⟩ (hcons ⟨rfl, rfl⟩ (h1 ⟨rfl, rfl⟩)))) (hzx w)
    | srem => exact hap (hap (hsd w) (hcons ⟨rfl, rfl⟩ (h1 ⟨rfl, rfl⟩))) (hzx w)
    | addNsw => exact hnsw .add w
    | subNsw => exact hnsw .sub w
    | mulNsw => exact hnsw .mul w
    | addNuw =>
      show ∀ i ∈ (if w.n < 64 then ldDC ++ [.op (binOp .add)] ++ nuwFit C w else ldDC ++ [.op (binOp .add), .jccA .b C.fault]), _
      split
      · exact hap (hap hdc (h1 (hbin _))) (hfit w)
      · exact hap hdc (hcons (hbin _) (h1 ⟨rfl, rfl⟩))
    | subNuw => exact hap hdc (hcons ⟨rfl, rfl⟩ (hcons ⟨rfl, rfl⟩ (h1 (hbin _))))
    | mulNuw =>
      show ∀ i ∈ (if w.n < 64 then ldDC ++ [.op (binOp .mul)] ++ nuwFit C w
        else ldAC ++ [.op (.muldiv .mul .q (.reg .rcx)), .jccA .o C.fault, movr .rdx .rax]), _
      split
      · exact hap (hap hdc (h1 (hbin _))) (hfit w)
      · exact hap hac (hcons ⟨rfl, rfl⟩ (hcons ⟨rfl, rfl⟩ (h1 ⟨rfl, rfl⟩)))

/-- The number of instructions of an operation's code. -/
def mcost (q : VIRL2.MOp) : Nat := (mopCode ⟨fun _ => 1, 0, 0, 0, fun _ => 0, fun _ => false, 0, false⟩ q).length

theorem mopCode_length (C : Ctx3) (q : VIRL2.MOp) : (mopCode C q).length = mcost q := by
  have := congrArg List.length (mopCode_er (C := C) (C' := ⟨fun _ => 1, 0, 0, 0, fun _ => 0, fun _ => false, 0, false⟩) q)
  simpa only [List.length_map, mcost] using this

/-! ## The contract, with its number -/

/-- `S3.OpSim` with at most N steps. -/
def OpSimN (C : Ctx3) (p : Program) (q : VIRL2.MOp) (N : Nat) : Prop :=
  ∀ (xs : List W) (cs : List VIRL2.Const) (u : Cpu) (rest : List AI), decWL q.args xs = some cs → cs.map encW = xs →
    u.stopped = false →
    CodeAt C p u.rip (mopCode C q ++ rest) → (∀ j (h : j < xs.length), rd u.mem (u.regs.get .r14 + slot j) = xs[j]) →
    ∃ n v, runP p n u = v ∧ n ≤ N ∧ v.stopped = false ∧ v.mem = u.mem ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → v.regs.get r = u.regs.get r) ∧
      match q.apply cs with
      | some r => v.rip = u.rip + BitVec.ofNat 64 (bytes C (mopCode C q)) ∧ v.regs.get .rdx = encW r
      | none => v.rip = C.fault

theorem s3ok_all (q : VIRL2.MOp) : s3ok q = true := by
  cases q with
  | chk o w => cases o <;> rfl
  | _ => rfl

/-- **opSimN_of.** Every operation meets its contract in at most as many steps as its code has instructions, wherever that code lies in p. The
    premises are S3's: FAULT's code is in p (`StepEnv.fault`), and the operation's code does not wrap round the address space. -/
theorem opSimN_of {C : Ctx3} {p : Program} (hC : ∀ o, 1 ≤ C.ilen o) (hF : canonical C.fault = true)
    (hE : CodeAt C p C.fault (exitCode stFault)) (q : VIRL2.MOp) (hb : bytes C (mopCode C q) < 2 ^ 64) : OpSimN C p q (mcost q) := by
  intro xs cs u rest hd henc hs hc hbuf
  set l := mopCode C q with hl
  have hsub : ∀ a i, ({ code := asm C u.rip l } : Program).at? a = some i → p.at? a = some i := by
    intro a i h
    obtain ⟨j, hj, rfl, rfl⟩ := at?_asm h
    exact codeAt_left hc j hj
  have hFne : ∀ j, j < l.length → addrAt C u.rip l j ≠ C.fault := by
    intro j hj he
    have h1 := codeAt_left hc j hj
    rw [he, codeAt_head (i := movi .rax stFault) hE, Option.some.injEq] at h1
    have h2 := (mop_fwd C q _ (List.getElem_mem hj)).2
    have h3 := congrArg Instr.op h1
    change Op.mov .q (.reg .rax) (.imm stFault) = _ at h3
    have key : ∀ i : AI, Op.mov .q (.reg .rax) (.imm stFault) = (i.toInstr C C.fault).op → raxImm i = true := by
      intro i hi
      cases i <;> simp only [AI.toInstr, reduceCtorEq] at hi
      subst hi; rfl
    rw [key _ h3] at h2; cases h2
  obtain ⟨n, v, hr, hvs, hrest⟩ := opSim_of_s3ok C { code := asm C u.rip l } hF q (s3ok_all q) xs cs u [] hd henc hs
    (by rw [List.append_nil]; exact codeAt_asm hC u.rip l hb) hbuf
  have hn : n ≤ l.length - 0 := block_bound hC (fun i hi => (mop_fwd C q i hi).1) hb hFne n 0 u (Nat.zero_le _)
    (by simp [addrAt, bytes_nil]) (by rw [hr]; exact hvs)
  refine ⟨n, v, ?_, by rw [← mopCode_length C q]; omega, hvs, hrest⟩
  rw [runP_sub hsub n u (by rw [hr]; exact hvs), hr]

end Brownfield.NS

#print axioms Brownfield.NS.block_bound
#print axioms Brownfield.NS.opSimN_of
