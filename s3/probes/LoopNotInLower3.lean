import S3.Driver3
/- Refuter C scratch. Claim under test: `P = lower3 …` and `CodeAt C P H (loopCode …)` are jointly unsatisfiable. -/
namespace CRef
open VIRC X86 S3

def opCall : Op → Bool
  | .call _ => true
  | _ => false

def isCall : AI → Bool
  | .op o => opCall o
  | .callA _ => true
  | _ => false

def nc (l : List AI) : Bool := l.all fun x => !isCall x

def popR : AI := .op (.pop .q (.reg .r12))

theorem nc_app {a b : List AI} (ha : nc a = true) (hb : nc b = true) : nc (a ++ b) = true := by
  simp only [nc, List.all_append, Bool.and_eq_true] at *
  exact ⟨ha, hb⟩

theorem nc_fm {α : Type} (l : List α) (f : α → List AI) (h : ∀ a, nc (f a) = true) : nc (l.flatMap f) = true := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons]; exact nc_app (h x) ih

theorem nc_arith (C : Ctx3) (t : Nat) (op : AOp) : nc (arithCode C t op) = true := by cases op <;> rfl

theorem nc_moves (s d : Nat) : ∀ n, nc (moves s d n) = true
  | 0 => rfl
  | n + 1 => by rw [moves]; exact nc_app (nc_moves s d n) rfl

theorem nc_evalTo (C : Ctx3) : ∀ (o : WOpd) (t : Nat), nc (evalTo C t o) = true := by
  intro o
  induction o with
  | slice off len => intro t; rw [evalTo]; exact nc_fm _ _ (fun j => rfl)
  | imm ws => intro t; rw [evalTo]; exact nc_fm _ _ (fun j => rfl)
  | arith op a b iha ihb => intro t; rw [evalTo]; exact nc_app (nc_app (iha _) (ihb _)) (nc_arith _ _ _)
  | bnot a ih => intro t; rw [evalTo]; exact nc_app (ih _) rfl
  | cat a b iha ihb => intro t; rw [evalTo]; exact nc_app (iha _) (ihb _)
  | take n a ih => intro t; rw [evalTo]; exact ih _
  | drop n a ih => intro t; rw [evalTo]; exact nc_app (ih _) (nc_moves _ _ _)
  | tag tg pad a ih => intro t; rw [evalTo]; exact nc_app (nc_app (ih _) rfl) (nc_fm _ _ (fun j => rfl))

theorem nc_ldChk (C : Ctx3) (off : Nat) : nc (ldChk C off) = true := by simp only [ldChk]; split <;> rfl
theorem nc_stChk (C : Ctx3) (off : Nat) : nc (stChk C off) = true := by simp only [stChk]; split <;> rfl
theorem nc_zx (w : VIRL2.Width) : nc (zx w) = true := by simp only [zx]; split <;> rfl
theorem nc_sx (w : VIRL2.Width) (r : GPR) : nc (sx w r) = true := by simp only [sx]; split <;> rfl
theorem nc_prependBuf (C : Ctx3) (s n : Nat) : nc (prependBuf C s n) = true := by
  simp only [prependBuf]; exact nc_app (nc_app rfl rfl) (nc_fm _ _ (fun j => rfl))
theorem nc_prependLoop (C : Ctx3) (pc : W) : nc (prependLoop C pc) = true := rfl
theorem nc_dispatchEntry (C : Ctx3) (wx i : Nat) (nx : W) : nc (dispatchEntry C wx i nx) = true := by
  simp only [dispatchEntry]
  refine nc_app (nc_app (nc_app (nc_app (nc_app rfl rfl) rfl) (nc_fm _ _ fun j => rfl)) ?_) rfl
  split <;> rfl
theorem nc_dispatch (C : Ctx3) (wx : Nat) : ∀ (fuel i : Nat) (pc : W), nc (dispatch C wx pc fuel i) = true
  | 0, _, _ => rfl
  | fuel + 1, i, pc => by rw [dispatch]; exact nc_app (nc_dispatchEntry _ _ _ _) (nc_dispatch C wx fuel _ _)

macro "ncl" : tactic => `(tactic| repeat' (first
  | rfl | exact nc_evalTo _ _ _ | exact nc_dispatch _ _ _ _ _ | exact nc_ldChk _ _ | exact nc_stChk _ _
  | exact nc_zx _ | exact nc_sx _ _ | exact nc_prependBuf _ _ _ | exact nc_prependLoop _ _
  | apply nc_app | split | simp only [chkCode, nswCode, mopCode, sdivPre]))

theorem nc_nsw (C : Ctx3) (o : VIRL2.Bin) (w : VIRL2.Width) : nc (nswCode C o w) = true := by
  cases o <;> simp only [nswCode] <;> split <;>
    first
    | exact nc_app (nc_app (nc_app (nc_app (nc_app (nc_app rfl (nc_sx _ _)) (nc_sx _ _)) rfl) (nc_sx _ _)) rfl) (nc_zx _)
    | exact nc_app rfl rfl

theorem nc_sdivPre (C : Ctx3) (w : VIRL2.Width) : nc (sdivPre C w) = true := by
  simp only [sdivPre]; exact nc_app (nc_app (nc_app rfl (nc_sx _ _)) (nc_sx _ _)) rfl

theorem nc_chk (C : Ctx3) (w : VIRL2.Width) (o : VIRL2.Chk) : nc (chkCode C w o) = true := by
  cases o with
  | shl => simp only [chkCode]; exact nc_app (nc_app (nc_app rfl rfl) rfl) (nc_zx _)
  | lshr => simp only [chkCode]; exact nc_app (nc_app (nc_app rfl rfl) rfl) (nc_zx _)
  | ashr => simp only [chkCode]; exact nc_app (nc_app (nc_app (nc_app rfl rfl) (nc_sx _ _)) rfl) (nc_zx _)
  | udiv => simp only [chkCode]; exact nc_app (nc_app rfl rfl) rfl
  | urem => simp only [chkCode]; exact nc_app rfl rfl
  | sdiv => simp only [chkCode]; exact nc_app (nc_app (nc_sdivPre _ _) rfl) (nc_zx _)
  | srem => simp only [chkCode]; exact nc_app (nc_app (nc_sdivPre _ _) rfl) (nc_zx _)
  | addNsw => simp only [chkCode]; exact nc_nsw _ _ _
  | subNsw => simp only [chkCode]; exact nc_nsw _ _ _
  | mulNsw => simp only [chkCode]; exact nc_nsw _ _ _
  | addNuw => simp only [chkCode]; split <;> first | exact nc_app (nc_app rfl rfl) rfl | exact nc_app rfl rfl
  | subNuw => simp only [chkCode]; exact nc_app rfl rfl
  | mulNuw => simp only [chkCode]; split <;> first | exact nc_app (nc_app rfl rfl) rfl | exact nc_app rfl rfl

theorem nc_mopCode (C : Ctx3) (q : VIRL2.MOp) : nc (mopCode C q) = true := by
  cases q with
  | bin o w => cases o <;> simp only [mopCode] <;> exact nc_app (nc_app rfl rfl) (nc_zx _)
  | un o w => cases o <;> simp only [mopCode] <;> exact nc_app rfl (nc_zx _)
  | cmp o w =>
    simp only [mopCode]
    refine nc_app (nc_app (nc_app rfl rfl) ?_) rfl
    split
    · exact nc_app (nc_sx _ _) (nc_sx _ _)
    · rfl
  | zext p => rfl
  | sext p => simp only [mopCode]; exact nc_app (nc_app rfl (nc_sx _ _)) (nc_zx _)
  | trunc p => simp only [mopCode]; exact nc_app rfl (nc_zx _)
  | ofInt w => simp only [mopCode]; exact nc_app rfl (nc_zx _)
  | toIntS w => simp only [mopCode]; exact nc_app rfl (nc_sx _ _)
  | toIntU w => rfl
  | chk o w => simp only [mopCode]; exact nc_chk _ _ _

theorem nc_mopPre (C : Ctx3) (q : VIRL2.MOp) (os : List WOpd) : nc (mopPre C q os) = true := by
  simp only [mopPre, evalArgs]
  exact nc_app (nc_app (nc_app (nc_evalTo _ _ _) (nc_mopCode _ _)) rfl) rfl

/-- Lists in which every call instruction is an `AI.callA` immediately followed by `pop r12`. -/
inductive CP : List AI → Prop
  | nc {l : List AI} : nc l = true → CP l
  | call (a : W) : CP [.callA a, popR]
  | app {a b : List AI} : CP a → CP b → CP (a ++ b)

theorem cp_callblock (pre pl : List AI) (p : W) (h1 : nc pre = true) (h2 : nc pl = true) :
    CP (pre ++ [.callA p] ++ ([popR] ++ pl)) := by
  have e : pre ++ [.callA p] ++ ([popR] ++ pl) = pre ++ ([.callA p, popR] ++ pl) := by simp
  rw [e]; exact .app (.nc h1) (.app (.call p) (.nc h2))

theorem cp_fm {α : Type} (l : List α) (f : α → List AI) (h : ∀ a, CP (f a)) : CP (l.flatMap f) := by
  induction l with
  | nil => exact .nc rfl
  | cons x xs ih => rw [List.flatMap_cons]; exact .app (h x) ih

theorem cp_gen (C : Ctx3) : ∀ (c : WCode) (pc : W), CP (gen C pc c) := by
  intro c
  induction c with
  | ret o => intro pc; simp only [gen]; exact .nc (by ncl)
  | letE c₁ c₂ ih₁ ih₂ =>
    intro pc; simp only [gen]
    refine CP.app (CP.app (cp_callblock _ _ _ ?_ ?_) (ih₂ _)) (ih₁ _)
    · ncl
    · ncl
  | load off idx k ih => intro pc; simp only [gen]; exact .app (.nc (by ncl)) (ih _)
  | store off idx v k ih => intro pc; simp only [gen]; exact .app (.nc (by ncl)) (ih _)
  | app f x => intro pc; simp only [gen]; exact .nc (by ncl)
  | ite o c₁ c₂ ih₁ ih₂ =>
    intro pc; simp only [gen]
    exact .app (.app (.app (.nc (by ncl)) (ih₁ _)) (.nc (by ncl))) (ih₂ _)
  | case o n₁ n₂ c₁ c₂ ih₁ ih₂ =>
    intro pc; simp only [gen]
    exact .app (.app (.app (.nc (by ncl)) (ih₁ _)) (.nc (by ncl))) (ih₂ _)
  | mop q os k ih => intro pc; simp only [gen]; exact .app (.nc (nc_mopPre _ _ _)) (ih _)

theorem cp_stub (m : W) : CP (entryStub m) :=
  cp_callblock [st .rbx 8 .rsp, .op (.push .q (.reg .r12))] [movi .rax stDone, st .rbx 0 .rax, .op .ret] m rfl rfl

theorem cp_all (C : Ctx3) (tbl : Table) (main : WCode) : CP (allCode C tbl main) := by
  simp only [allCode]
  exact .app (.app (.app (.app (.app (cp_stub _) (.nc rfl)) (.nc rfl)) (.nc rfl)) (cp_gen _ _ _)) (cp_fm _ _ fun p => cp_gen _ _ _)

theorem cp_call {l : List AI} (h : CP l) : ∀ (j : Nat) (x : AI), l[j]? = some x → isCall x = true →
    (∃ a, x = .callA a) ∧ l[j + 1]? = some popR := by
  induction h with
  | @nc l h =>
    intro j x hx hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    have := List.all_eq_true.mp h _ (List.getElem_mem hj)
    simp [hc] at this
  | call a =>
    intro j x hx hc
    match j with
    | 0 =>
      have hx' : x = .callA a := by simpa using hx.symm
      subst hx'; exact ⟨⟨a, rfl⟩, rfl⟩
    | 1 =>
      have hx' : x = popR := by simpa using hx.symm
      subst hx'
      have : isCall popR = false := rfl
      rw [this] at hc; cases hc
    | j + 2 => simp at hx
  | @app a b ha hb iha ihb =>
    intro j x hx hc
    by_cases hj : j < a.length
    · rw [List.getElem?_append_left hj] at hx
      obtain ⟨h1, h2⟩ := iha j x hx hc
      refine ⟨h1, ?_⟩
      obtain ⟨hj1, -⟩ := List.getElem?_eq_some_iff.mp h2
      rw [List.getElem?_append_left hj1]; exact h2
    · rw [List.getElem?_append_right (by omega)] at hx
      obtain ⟨h1, h2⟩ := ihb _ x hx hc
      refine ⟨h1, ?_⟩
      rw [List.getElem?_append_right (by omega)]
      have e : j + 1 - a.length = j - a.length + 1 := by omega
      rw [e]; exact h2

theorem at_mem {p : Program} {a : W} {i : Instr} (h : p.at? a = some i) : (a, i) ∈ p.code := by
  unfold Program.at? at h
  cases hf : p.code.find? (fun q => q.1 == a) with
  | none => rw [hf] at h; simp at h
  | some q =>
    rw [hf] at h
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    obtain ⟨qa, qi⟩ := q
    simp at h h1
    subst h; subst h1; exact h2

theorem toInstr_call (C : Ctx3) (x : AI) (pc pc' a : W) (h : x.toInstr C pc = (AI.callA a).toInstr C pc') :
    isCall x = true := by
  cases x with
  | op o =>
    have h' := congrArg Instr.op h
    simp only [AI.toInstr] at h'
    subst h'; rfl
  | jccA c t => simp [AI.toInstr] at h
  | jmpA t => simp [AI.toInstr] at h
  | callA t => rfl

/-- **The repro.** No program built by `lower3B` holds the driver's loop code at any address. -/
theorem loop_not_in_lower3 {bc : Bool} {ilen : Op → Nat} {tbl : Table} {main : WCode} {base : W} {C : Ctx3} {P : Program}
    {H X env0 : W}
    (hCdef : C = ctxOfB bc ilen tbl main base) (hP : P = lower3B bc ilen tbl main base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C tbl main) < 2 ^ 64) (hcode : CodeAt C P H (loopCode base env0 X H)) : False := by
  have hCi : ∀ o, 1 ≤ C.ilen o := by subst hCdef; exact hC
  have hPc : P = { code := asm C base (allCode C tbl main) } := by subst hCdef; exact hP
  have hAll := codeAt_asm hCi base (allCode C tbl main) hb
  have a0 : addrAt C H (loopCode base env0 X H) 0 = H := by simp [addrAt, bytes]
  have a1 : addrAt C H (loopCode base env0 X H) 1 = H + 5 := by simp [addrAt, loopCode, bytes, AI.size]
  have h0 : P.at? (addrAt C H (loopCode base env0 X H) 0) =
      some ((AI.callA base).toInstr C (addrAt C H (loopCode base env0 X H) 0)) := hcode 0 (by simp [loopCode])
  have h1 : P.at? (addrAt C H (loopCode base env0 X H) 1) =
      some ((ld .rax .rbx 0).toInstr C (addrAt C H (loopCode base env0 X H) 1)) := hcode 1 (by simp [loopCode, loopTail])
  rw [a0] at h0; rw [a1] at h1
  have m0 := at_mem h0
  rw [hPc] at m0
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem m0
  have hjl : j < (allCode C tbl main).length := by simpa [asm_length] using hj
  rw [asm_getElem C base (allCode C tbl main) j hjl] at hje
  obtain ⟨hA, hI⟩ := Prod.mk.inj hje
  have hcall := toInstr_call C _ _ _ _ hI
  obtain ⟨⟨a, hxa⟩, hnext⟩ := cp_call (cp_all C tbl main) j _ (List.getElem?_eq_getElem hjl) hcall
  obtain ⟨hj1, e1⟩ := List.getElem?_eq_some_iff.mp hnext
  have hA1 := hAll (j + 1) hj1
  have eaddr : addrAt C base (allCode C tbl main) (j + 1) = H + 5 := by
    rw [← hA]
    simp only [addrAt]
    rw [List.take_succ_eq_append_getElem hjl, bytes_append, hxa, ofNat_add64, ← BitVec.add_assoc]
    simp [bytes, AI.size]
  rw [eaddr, e1, ← hPc, h1] at hA1
  simp [AI.toInstr, popR, ld] at hA1

/-- The same at `drv_iter`'s own premise names (`ctxOf`, `lower3`, `L.env0`). -/
theorem driver_premises_empty {ilen : Op → Nat} {tbl : Table} {main : WCode} {base : W} {C : Ctx3} {P : Program} {L : Lay3}
    {H X : W} (hCdef : C = ctxOf ilen tbl main base) (hP : P = lower3 ilen tbl main base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C tbl main) < 2 ^ 64) (hcode : CodeAt C P H (loopCode base L.env0 X H)) : False :=
  loop_not_in_lower3 (bc := true) hCdef hP hC hb hcode

#print axioms loop_not_in_lower3
#print axioms driver_premises_empty
end CRef

namespace CRef
open VIRC VIRL1 VIRL2 X86 S3
/-- `S3.drv_iter`'s own binder list (s3/S3/Driver3.lean:256–271 at 1cc677e), conclusion replaced by `False`. -/
example (e : Tm₂) (hty : HasType₂ [tcap] [true] e tcap) (hw : Tm.wfB [tcap].length e = true)
    (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true) (hT : (lower2T [tcap] e []).2.length < 2 ^ 64) {p : Int} {σ σ₁ : Store}
    (hs : Steps₂ (instL 0 [(Atom.const (.cap p) : Atom₂)] e, σ) (.ret (.const (.cap p)), σ₁))
    {lay : Int → W} {m : WMem} {ρw : List W}
    (he : EnvRel (lower2T [tcap] e []).2 lay σ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) ρw)
    (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {P : Program} {L : Lay3} {H X : W}
    (hCdef : C = ctxOf ilen (lower2T [tcap] e []).2 (lower2T [tcap] e []).1 base)
    (hP : P = lower3 ilen (lower2T [tcap] e []).2 (lower2T [tcap] e []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T [tcap] e []).2 (lower2T [tcap] e []).1) < 2 ^ 64)
    (hNm : needW (lower2T [tcap] e []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T [tcap] e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, P.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    (hcode : CodeAt C P H (loopCode base L.env0 X H)) (hbase : canonical base = true) (hX : canonical X = true)
    (hH : canonical H = true) (hret : L.ret0 = H + 5) (hN : 2 ≤ L.bufN) (hE : L.env0.toNat + 8 * 2 ≤ L.envTop.toNat)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a) {s : Cpu} (hA : AtHead L H ρw m s) : False :=
  driver_premises_empty hCdef hP hC hb hcode

/-- CONTROL (satisfiable): the loop code CAN sit in a program — one assembled from it. So `CodeAt … loopCode` alone is not empty. -/
example (C : Ctx3) (hC : ∀ o, 1 ≤ C.ilen o) (H base env0 X : W) (hb : bytes C (loopCode base env0 X H) < 2 ^ 64) :
    CodeAt C { code := asm C H (loopCode base env0 X H) } H (loopCode base env0 X H) := codeAt_asm hC H _ hb

/-- CONTROL (satisfiable): `P = lower3B …` does hold code at an address — its own entry stub (`lower3_placed`). -/
example {bc : Bool} {ilen : X86.Op → Nat} {tbl : Table} {main : WCode} {base : W} {C : Ctx3} {P : Program}
    (hCdef : C = ctxOfB bc ilen tbl main base) (hP : P = lower3B bc ilen tbl main base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C tbl main) < 2 ^ 64) : CodeAt C P base (entryStub (mainAddr C)) :=
  (lower3_placed hCdef hP hC hb).1
end CRef
