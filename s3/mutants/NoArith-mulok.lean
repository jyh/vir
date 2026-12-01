/-
  O95 compiler, K-M2 (OBJECT-MODINT §5, RULED as one compiler theorem; compiler/DECLARATIONS-S3.md Addendum 31, written before
  this file): a program with no `int`-typed arithmetic (L1's `add`, `sub`, `mul`) compiles to code with NO OVERFLOW check, and
  so it has NO OVERFLOW ending. By induction over the lowering, never per program.
  - S2: the lowered word code and its table carry no checked `arith` (`lower2T_noOvf`), so no word run reaches `.ovf`
    (`wn_noovf`, with no typing, layout or value premise).
  - S3: the generated code never names the OVERFLOW exit's address (`gen_ovf`), and `compile_x86`'s clauses hold with every
    OVF disjunct removed (`compile_x86_noarith`).
  A new file. No existing file is edited except S3.lean, which imports it. K5's semantic `compile_noovf` is neither used nor
  replaced.
-/
import S3.Cross3
import VIRC.NoOvf

namespace S3
open VIRC VIRL1 VIRL2 X86

/-! ## The source predicate: no `int` arithmetic, anywhere (λ and fix bodies included). -/

/-- L1's checked integer arithmetic: the three operators whose S2 code can answer `.ovf`. -/
def Prim.isArith : L1.Prim → Bool
  | .add => true
  | .sub => true
  | .mul => false  -- MUTANT mulok (DECLARATIONS-S3 Addendum 31)
  | _ => false

mutual
def Atom.noArith : Atom₂ → Bool
  | .var _ => true
  | .const _ => true
  | .prim p as => !Prim.isArith p && Atom.noArithL as
  | .lam _ e => Tm.noArith e
  | .fix _ _ e => Tm.noArith e
  | .pair a₁ a₂ => Atom.noArith a₁ && Atom.noArith a₂
  | .fst a => Atom.noArith a
  | .snd a => Atom.noArith a
  | .inl _ a => Atom.noArith a
  | .inr _ a => Atom.noArith a
def Atom.noArithL : List Atom₂ → Bool
  | [] => true
  | a :: as => Atom.noArith a && Atom.noArithL as
def Tm.noArith : Tm₂ → Bool
  | .ret a => Atom.noArith a
  | .letE _ e₁ e₂ => Tm.noArith e₁ && Tm.noArith e₂
  | .letOp _ as _ e => Atom.noArithL as && Tm.noArith e
  | .app a₁ a₂ => Atom.noArith a₁ && Atom.noArith a₂
  | .ite a e₁ e₂ => Atom.noArith a && Tm.noArith e₁ && Tm.noArith e₂
  | .case a e₁ e₂ => Atom.noArith a && Tm.noArith e₁ && Tm.noArith e₂
end

/-- Witness (negative): `run_ovf`'s program, 2⁶² · 2, has `int` arithmetic. -/
theorem noArith_rejects_mul : Tm.noArith (.ret (.prim .mul [.const (.int (2 ^ 62)), .const (.int 2)]) : Tm₂) = false := by
  decide

/-- Witness (positive): compares and `max` are not arithmetic. -/
theorem noArith_accepts_cmp_max :
    Tm.noArith (.ret (.prim .lt [.prim .max [.const (.int 2), .const (.int 3)], .const (.int 4)]) : Tm₂) = true := by
  decide

/-! ## The word predicate: no checked `arith`. -/

/-- The word operators that can answer `.ovf` (`AOp.apply`'s `chk`). -/
def AOp.isChk : AOp → Bool
  | .add => true
  | .sub => true
  | .mul => true
  | _ => false

def WOpd.noOvf : WOpd → Bool
  | .slice _ _ => true
  | .imm _ => true
  | .arith op a b => !AOp.isChk op && WOpd.noOvf a && WOpd.noOvf b
  | .bnot a => WOpd.noOvf a
  | .cat a b => WOpd.noOvf a && WOpd.noOvf b
  | .take _ a => WOpd.noOvf a
  | .drop _ a => WOpd.noOvf a
  | .tag _ _ a => WOpd.noOvf a

def WCode.noOvf : WCode → Bool
  | .ret o => WOpd.noOvf o
  | .letE c₁ c₂ => WCode.noOvf c₁ && WCode.noOvf c₂
  | .load _ idx k => WOpd.noOvf idx && WCode.noOvf k
  | .store _ idx v k => WOpd.noOvf idx && WOpd.noOvf v && WCode.noOvf k
  | .app f x => WOpd.noOvf f && WOpd.noOvf x
  | .ite o c₁ c₂ => WOpd.noOvf o && WCode.noOvf c₁ && WCode.noOvf c₂
  | .case o _ _ c₁ c₂ => WOpd.noOvf o && WCode.noOvf c₁ && WCode.noOvf c₂
  | .mop _ os k => os.all WOpd.noOvf && WCode.noOvf k

/-- Every entry of the table is `noOvf`. -/
def TblNoOvf (t : Table) : Prop := ∀ p ∈ t, WCode.noOvf p.2 = true

theorem TblNoOvf.nil : TblNoOvf [] := by simp [TblNoOvf]

theorem TblNoOvf.push {t : Table} {b : Bool} {c : WCode} (ht : TblNoOvf t) (hc : WCode.noOvf c = true) :
    TblNoOvf (t ++ [(b, c)]) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ht p h
  · simp only [List.mem_singleton] at h; subst h; exact hc

theorem TblNoOvf.set {t : Table} {i : Nat} {b : Bool} {c : WCode} (ht : TblNoOvf t) (hc : WCode.noOvf c = true) :
    TblNoOvf (t.set i (b, c)) := by
  intro p hp
  rcases List.mem_or_eq_of_mem_set hp with h | h
  · exact ht p h
  · subst h; exact hc

/-! ## The lowering keeps it (Table.lean's `lower2*_keeps` recursion). -/

theorem primW_noOvf (p : L1.Prim) (os : List WOpd) (hp : (!Prim.isArith p) = true) (ho : os.all WOpd.noOvf = true) :
    WOpd.noOvf (primW p os) = true := by
  unfold primW
  split <;> simp_all [Prim.isArith, WOpd.noOvf, AOp.isChk]

theorem opCode_noOvf (Γ : Ctx S₂) (o : VIRL2.Op) (as : List Atom₂) (os : List WOpd) (k : WCode)
    (ho : os.all WOpd.noOvf = true) (hk : WCode.noOvf k = true) : WCode.noOvf (opCode Γ o as os k) = true := by
  unfold opCode
  split <;> simp_all [WCode.noOvf, placeholder, WOpd.noOvf]

mutual
theorem lower2A_noOvf : ∀ (Γ : Ctx S₂) (a : Atom₂) (t : Table), Atom.noArith a = true → TblNoOvf t →
    WOpd.noOvf (lower2A Γ a t).1 = true ∧ TblNoOvf (lower2A Γ a t).2
  | _, .var _, _, _, ht => by simp only [lower2A]; exact ⟨rfl, ht⟩
  | _, .const (.int _), _, _, ht => by simp only [lower2A]; exact ⟨rfl, ht⟩
  | _, .const (.bool _), _, _, ht => by simp only [lower2A]; exact ⟨rfl, ht⟩
  | _, .const .unit, _, _, ht => by simp only [lower2A]; exact ⟨rfl, ht⟩
  | _, .const (.cap _), _, _, ht => by simp only [lower2A]; exact ⟨rfl, ht⟩
  | _, .const (.bits _ _), _, _, ht => by simp only [lower2A]; exact ⟨rfl, ht⟩
  | Γ, .prim p as, t, h, ht => by
      simp only [Atom.noArith, Bool.and_eq_true] at h
      have r := lower2L_noOvf Γ as t h.2 ht
      simp only [lower2A]
      exact ⟨primW_noOvf p _ h.1 r.1, r.2⟩
  | _, .lam τ e, t, h, ht => by
      simp only [Atom.noArith] at h
      have r := lower2T_noOvf [τ] e (t ++ [(false, placeholder)]) h (ht.push rfl)
      simp only [lower2A]
      exact ⟨rfl, r.2.set r.1⟩
  | _, .fix τ₁ τ₂ e, t, h, ht => by
      simp only [Atom.noArith] at h
      have r := lower2T_noOvf [τ₁, .arr τ₁ τ₂] e (t ++ [(true, placeholder)]) h (ht.push rfl)
      simp only [lower2A]
      exact ⟨rfl, r.2.set r.1⟩
  | Γ, .pair a₁ a₂, t, h, ht => by
      simp only [Atom.noArith, Bool.and_eq_true] at h
      have r₁ := lower2A_noOvf Γ a₁ t h.1 ht
      have r₂ := lower2A_noOvf Γ a₂ _ h.2 r₁.2
      simp only [lower2A, WOpd.noOvf, Bool.and_eq_true]
      exact ⟨⟨r₁.1, r₂.1⟩, r₂.2⟩
  | Γ, .fst a, t, h, ht => by
      simp only [Atom.noArith] at h
      have r := lower2A_noOvf Γ a t h ht
      cases hi : inferA Γ a with
      | none => simp only [lower2A, hi]; exact r
      | some ty => cases ty <;> simp only [lower2A, hi, WOpd.noOvf] <;> exact r
  | Γ, .snd a, t, h, ht => by
      simp only [Atom.noArith] at h
      have r := lower2A_noOvf Γ a t h ht
      cases hi : inferA Γ a with
      | none => simp only [lower2A, hi]; exact r
      | some ty => cases ty <;> simp only [lower2A, hi, WOpd.noOvf] <;> exact r
  | Γ, .inl _ a, t, h, ht => by
      simp only [Atom.noArith] at h
      have r := lower2A_noOvf Γ a t h ht
      cases hi : inferA Γ a with
      | none => simp only [lower2A, hi]; exact r
      | some ty => simp only [lower2A, hi, WOpd.noOvf]; exact r
  | Γ, .inr _ a, t, h, ht => by
      simp only [Atom.noArith] at h
      have r := lower2A_noOvf Γ a t h ht
      cases hi : inferA Γ a with
      | none => simp only [lower2A, hi]; exact r
      | some ty => simp only [lower2A, hi, WOpd.noOvf]; exact r
theorem lower2L_noOvf : ∀ (Γ : Ctx S₂) (as : List Atom₂) (t : Table), Atom.noArithL as = true → TblNoOvf t →
    (lower2L Γ as t).1.all WOpd.noOvf = true ∧ TblNoOvf (lower2L Γ as t).2
  | _, [], _, _, ht => by simp only [lower2L]; exact ⟨rfl, ht⟩
  | Γ, a :: as, t, h, ht => by
      simp only [Atom.noArithL, Bool.and_eq_true] at h
      have r := lower2A_noOvf Γ a t h.1 ht
      have rs := lower2L_noOvf Γ as _ h.2 r.2
      simp only [lower2L, List.all_cons, Bool.and_eq_true]
      exact ⟨⟨r.1, rs.1⟩, rs.2⟩
theorem lower2T_noOvf : ∀ (Γ : Ctx S₂) (e : Tm₂) (t : Table), Tm.noArith e = true → TblNoOvf t →
    WCode.noOvf (lower2T Γ e t).1 = true ∧ TblNoOvf (lower2T Γ e t).2
  | Γ, .ret a, t, h, ht => by
      simp only [Tm.noArith] at h
      have r := lower2A_noOvf Γ a t h ht
      simp only [lower2T, WCode.noOvf]
      exact r
  | Γ, .letE τ e₁ e₂, t, h, ht => by
      simp only [Tm.noArith, Bool.and_eq_true] at h
      have r₁ := lower2T_noOvf Γ e₁ t h.1 ht
      have r₂ := lower2T_noOvf (τ :: Γ) e₂ _ h.2 r₁.2
      simp only [lower2T, WCode.noOvf, Bool.and_eq_true]
      exact ⟨⟨r₁.1, r₂.1⟩, r₂.2⟩
  | Γ, .letOp o as τ e, t, h, ht => by
      simp only [Tm.noArith, Bool.and_eq_true] at h
      have rs := lower2L_noOvf Γ as t h.1 ht
      have rk := lower2T_noOvf (τ :: Γ) e _ h.2 rs.2
      simp only [lower2T]
      exact ⟨opCode_noOvf Γ o as _ _ rs.1 rk.1, rk.2⟩
  | Γ, .app a₁ a₂, t, h, ht => by
      simp only [Tm.noArith, Bool.and_eq_true] at h
      have r₁ := lower2A_noOvf Γ a₁ t h.1 ht
      have r₂ := lower2A_noOvf Γ a₂ _ h.2 r₁.2
      simp only [lower2T, WCode.noOvf, Bool.and_eq_true]
      exact ⟨⟨r₁.1, r₂.1⟩, r₂.2⟩
  | Γ, .ite a e₁ e₂, t, h, ht => by
      simp only [Tm.noArith, Bool.and_eq_true] at h
      have r := lower2A_noOvf Γ a t h.1.1 ht
      have r₁ := lower2T_noOvf Γ e₁ _ h.1.2 r.2
      have r₂ := lower2T_noOvf Γ e₂ _ h.2 r₁.2
      simp only [lower2T, WCode.noOvf, Bool.and_eq_true]
      exact ⟨⟨⟨r.1, r₁.1⟩, r₂.1⟩, r₂.2⟩
  | Γ, .case a e₁ e₂, t, h, ht => by
      simp only [Tm.noArith, Bool.and_eq_true] at h
      have r := lower2A_noOvf Γ a t h.1.1 ht
      cases hi : inferA Γ a with
      | none => simp only [lower2T, hi]; exact ⟨rfl, r.2⟩
      | some ty =>
        cases ty
        case sum t₁ t₂ =>
          have r₁ := lower2T_noOvf (t₁ :: Γ) e₁ _ h.1.2 r.2
          have r₂ := lower2T_noOvf (t₂ :: Γ) e₂ _ h.2 r₁.2
          simp only [lower2T, hi, WCode.noOvf, Bool.and_eq_true]
          exact ⟨⟨⟨r.1, r₁.1⟩, r₂.1⟩, r₂.2⟩
        all_goals (simp only [lower2T, hi]; exact ⟨rfl, r.2⟩)
end

/-! ## S2: a `noOvf` word run never reaches `.ovf`. No typing, layout or value premise. -/

theorem bind_ne_ovf {r : WRes} {f : List W → WRes} (hr : r ≠ .ovf) (hf : ∀ xs, f xs ≠ .ovf) : r.bind f ≠ .ovf := by
  cases r with
  | ok ws => exact hf ws
  | ovf => exact absurd rfl hr
  | bad => simp [WRes.bind]

theorem apply_ne_ovf {op : AOp} (h : (!AOp.isChk op) = true) (x y : W) : op.apply x y ≠ .ovf := by
  cases op <;> simp_all [AOp.isChk, AOp.apply]

theorem evalW_ne_ovf (ρ : List W) : ∀ (o : WOpd), WOpd.noOvf o = true → evalW ρ o ≠ .ovf
  | .slice _ _, _ => slice_noovf ρ _ _
  | .imm _, _ => by simp [evalW]
  | .arith op a b, h => by
      simp only [WOpd.noOvf, Bool.and_eq_true] at h
      simp only [evalW]
      refine bind_ne_ovf (evalW_ne_ovf ρ a h.1.2) fun xs => bind_ne_ovf (evalW_ne_ovf ρ b h.2) fun ys => ?_
      split
      · exact apply_ne_ovf h.1.1 _ _
      · simp
  | .bnot a, h => by
      simp only [WOpd.noOvf] at h
      simp only [evalW]
      refine bind_ne_ovf (evalW_ne_ovf ρ a h) fun xs => ?_
      split <;> simp
  | .cat a b, h => by
      simp only [WOpd.noOvf, Bool.and_eq_true] at h
      simp only [evalW]
      exact bind_ne_ovf (evalW_ne_ovf ρ a h.1) fun _ => bind_ne_ovf (evalW_ne_ovf ρ b h.2) fun _ => by simp
  | .take _ a, h => by
      simp only [WOpd.noOvf] at h
      simp only [evalW]
      exact bind_ne_ovf (evalW_ne_ovf ρ a h) fun _ => by simp
  | .drop _ a, h => by
      simp only [WOpd.noOvf] at h
      simp only [evalW]
      exact bind_ne_ovf (evalW_ne_ovf ρ a h) fun _ => by simp
  | .tag _ _ a, h => by
      simp only [WOpd.noOvf] at h
      simp only [evalW]
      exact bind_ne_ovf (evalW_ne_ovf ρ a h) fun _ => by simp

theorem heads_noOvf {c : WCode} (hc : WCode.noOvf c = true) : ∀ o ∈ c.heads, WOpd.noOvf o = true := by
  cases c <;> simp_all [WCode.heads, WCode.noOvf, List.all_eq_true]

/-- Every pending continuation's code is `noOvf`. -/
def KOk (k : List (WCode × List W)) : Prop := ∀ p ∈ k, WCode.noOvf p.1 = true

theorem KOk_cons {c : WCode} {ρ : List W} {k : List (WCode × List W)} :
    KOk ((c, ρ) :: k) ↔ WCode.noOvf c = true ∧ KOk k := by
  simp [KOk]

/-- The word-state invariant: every code still to run is `noOvf`; never `.ovf`. -/
def NoOvfSt : WSt → Prop
  | .run c _ k => WCode.noOvf c = true ∧ KOk k
  | .done _ => True
  | .fault => True
  | .ovf => False

theorem stepW_keeps {tbl : Table} (ht : TblNoOvf tbl) {c : WCode} {ρ : List W} {k : List (WCode × List W)} {m : WMem}
    {s' : WSt × WMem} (hc : WCode.noOvf c = true) (hk : KOk k)
    (h : stepW tbl (.run c ρ k, m) = some s') : NoOvfSt s'.1 := by
  have hno : s'.1 ≠ .ovf := VIRC.stepW_noovf (fun o ho => evalW_ne_ovf ρ o (heads_noOvf hc o ho)) h
  have htb : ∀ i b c', tbl[i]? = some (b, c') → WCode.noOvf c' = true :=
    fun i b c' hi => ht _ (List.mem_of_getElem? hi)
  cases c
  case mop q os c =>
    simp only [WCode.noOvf, Bool.and_eq_true] at hc
    cases hx : evalWL ρ os with
    | ovf => simp [stepW, hx] at h; subst h; exact absurd rfl hno
    | bad => simp [stepW, hx] at h
    | ok xs =>
      cases hd : decWL q.args xs with
      | none => simp [stepW, hx, hd] at h
      | some cs =>
        cases ha : q.apply cs with
        | none => simp [stepW, hx, hd, ha] at h; subst h; simp [NoOvfSt]
        | some r => simp [stepW, hx, hd, ha] at h; subst h; simp only [NoOvfSt]; exact ⟨hc.2, hk⟩
  all_goals
    simp only [WCode.noOvf, Bool.and_eq_true] at hc
    simp only [stepW] at h
    (repeat' split at h) <;>
    (try simp only [Option.some.injEq, reduceCtorEq] at h) <;> (try subst h) <;>
    (try simp only [NoOvfSt, KOk_cons]) <;>
    first
      | exact trivial
      | exact absurd rfl hno
      | exact ⟨hc.2, hk⟩
      | exact ⟨hc.1.2, hk⟩
      | exact ⟨hc.1, hc.2, hk⟩
      | exact ⟨htb _ _ _ (by assumption), hk⟩
      | (simp only [KOk_cons] at hk; exact hk)

theorem wn_noovf {tbl : Table} (ht : TblNoOvf tbl) :
    ∀ {n : Nat} {s s' : WSt × WMem}, WN tbl n s s' → NoOvfSt s.1 → NoOvfSt s'.1
  | _, _, _, .refl _, h => h
  | _, s, _, .step hs hn, h => by
      obtain ⟨st, m⟩ := s
      cases st with
      | run c ρ k =>
        simp only [NoOvfSt] at h
        exact wn_noovf ht hn (stepW_keeps ht h.1 h.2 hs)
      | done _ => simp [stepW] at hs
      | fault => simp [stepW] at hs
      | ovf => simp [NoOvfSt] at h

/-- K-M2 at S2: a program with no `int` arithmetic lowers to word code whose runs never reach `.ovf`, from ANY environment
and memory. -/
theorem lower_noovf (Γ₀ : Ctx S₂) (e : Tm₂) (hna : Tm.noArith e = true) (ρ : List W) (m : WMem) :
    ∀ k W', WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρ [], m) W' → W'.1 ≠ .ovf := by
  intro k W' hW hov
  have r := lower2T_noOvf Γ₀ e [] hna TblNoOvf.nil
  have h0 : NoOvfSt (WSt.run (lower2T Γ₀ e []).1 ρ [], m).1 := by
    simp only [NoOvfSt]; exact ⟨r.1, by simp [KOk]⟩
  have := wn_noovf r.2 hW h0
  rw [hov] at this
  simp [NoOvfSt] at this

/-! ## S3: the code never names the OVERFLOW exit's address. -/

/-- The same context with the OVERFLOW exit at x. Code that is equal under every x has no OVERFLOW check. -/
def Ctx3.withOvf (C : Ctx3) (x : W) : Ctx3 := { C with ovf := x }

section
variable (C : Ctx3) (x : W)

theorem bytes_ovf (l : List AI) : bytes (C.withOvf x) l = bytes C l := rfl
theorem envRoom_ovf (n : Nat) : envRoom (C.withOvf x) n = envRoom C n := rfl
theorem stackRoom_ovf : stackRoom (C.withOvf x) = stackRoom C := rfl
theorem prependLoop_ovf (pc : W) : prependLoop (C.withOvf x) pc = prependLoop C pc := rfl
theorem prependBuf_ovf (s n : Nat) : prependBuf (C.withOvf x) s n = prependBuf C s n := rfl
theorem ldChk_ovf (off : Nat) : ldChk (C.withOvf x) off = ldChk C off := rfl
theorem stChk_ovf (off : Nat) : stChk (C.withOvf x) off = stChk C off := rfl
theorem dispatchEntry_ovf (wx i : Nat) (next : W) : dispatchEntry (C.withOvf x) wx i next = dispatchEntry C wx i next := rfl
theorem tblLen_ovf : (C.withOvf x).tblLen = C.tblLen := rfl
theorem fault_ovf : (C.withOvf x).fault = C.fault := rfl

theorem mopCode_ovf (q : VIRL2.MOp) : mopCode (C.withOvf x) q = mopCode C q := by
  cases q <;> (try cases ‹VIRL2.Chk›) <;> rfl

theorem dispatch_ovf (wx : Nat) : ∀ (fuel i : Nat) (pc : W), dispatch (C.withOvf x) wx pc fuel i = dispatch C wx pc fuel i
  | 0, _, _ => rfl
  | fuel + 1, i, pc => by
      simp only [dispatch, bytes_ovf, dispatchEntry_ovf, dispatch_ovf wx fuel (i + 1)]

theorem arithCode_ovf (t : Nat) (op : AOp) (h : (!AOp.isChk op) = true) :
    arithCode (C.withOvf x) t op = arithCode C t op := by
  cases op <;> simp_all [AOp.isChk, arithCode]

theorem evalTo_ovf : ∀ (o : WOpd) (t : Nat), WOpd.noOvf o = true → evalTo (C.withOvf x) t o = evalTo C t o
  | .slice _ _, _, _ => by simp only [evalTo]
  | .imm _, _, _ => by simp only [evalTo]
  | .arith op a b, t, h => by
      simp only [WOpd.noOvf, Bool.and_eq_true] at h
      simp only [evalTo, evalTo_ovf a t h.1.2, evalTo_ovf b (t + 1) h.2, arithCode_ovf C x t op h.1.1]
  | .bnot a, t, h => by
      simp only [WOpd.noOvf] at h
      simp only [evalTo, evalTo_ovf a t h]
  | .cat a b, t, h => by
      simp only [WOpd.noOvf, Bool.and_eq_true] at h
      simp only [evalTo, evalTo_ovf a t h.1, evalTo_ovf b _ h.2]
  | .take _ a, t, h => by
      simp only [WOpd.noOvf] at h
      simp only [evalTo, evalTo_ovf a t h]
  | .drop _ a, t, h => by
      simp only [WOpd.noOvf] at h
      simp only [evalTo, evalTo_ovf a t h]
  | .tag _ _ a, t, h => by
      simp only [WOpd.noOvf] at h
      simp only [evalTo, evalTo_ovf a _ h]

theorem catOf_noOvf : ∀ (os : List WOpd), os.all WOpd.noOvf = true → WOpd.noOvf (catOf os) = true
  | [], _ => rfl
  | o :: os, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [catOf, WOpd.noOvf, Bool.and_eq_true]
      exact ⟨h.1, catOf_noOvf os h.2⟩

theorem mopPre_ovf (q : VIRL2.MOp) (os : List WOpd) (h : os.all WOpd.noOvf = true) :
    mopPre (C.withOvf x) q os = mopPre C q os := by
  simp only [mopPre, evalArgs, evalTo_ovf C x _ 0 (catOf_noOvf os h), mopCode_ovf, envRoom_ovf]

/-- **No OVERFLOW check at x86:** the code `gen` emits for `noOvf` word code is the same wherever the OVERFLOW exit is. -/
theorem gen_ovf : ∀ (c : WCode) (pc : W), WCode.noOvf c = true → gen (C.withOvf x) pc c = gen C pc c
  | .ret o, _, h => by
      simp only [WCode.noOvf] at h
      simp only [gen, evalTo_ovf C x o 0 h]
  | .letE c₁ c₂, _, h => by
      simp only [WCode.noOvf, Bool.and_eq_true] at h
      simp only [gen, stackRoom_ovf, prependLoop_ovf, bytes_ovf, gen_ovf c₂ _ h.2, gen_ovf c₁ _ h.1]
  | .load off idx k, _, h => by
      simp only [WCode.noOvf, Bool.and_eq_true] at h
      simp only [gen, evalTo_ovf C x idx 0 h.1, ldChk_ovf, envRoom_ovf, bytes_ovf, gen_ovf k _ h.2]
  | .store off idx v k, _, h => by
      simp only [WCode.noOvf, Bool.and_eq_true] at h
      simp only [gen, evalTo_ovf C x idx 0 h.1.1, evalTo_ovf C x v 1 h.1.2, stChk_ovf, envRoom_ovf, bytes_ovf,
        gen_ovf k _ h.2]
  | .app f y, _, h => by
      simp only [WCode.noOvf, Bool.and_eq_true] at h
      simp only [gen, evalTo_ovf C x f _ h.1, evalTo_ovf C x y 0 h.2, bytes_ovf, tblLen_ovf, dispatch_ovf]
  | .ite o c₁ c₂, _, h => by
      simp only [WCode.noOvf, Bool.and_eq_true] at h
      simp only [gen, evalTo_ovf C x o 0 h.1.1, bytes_ovf, fault_ovf, gen_ovf c₁ _ h.1.2, gen_ovf c₂ _ h.2]
  | .case o n₁ n₂ c₁ c₂, _, h => by
      simp only [WCode.noOvf, Bool.and_eq_true] at h
      simp only [gen, evalTo_ovf C x o 0 h.1.1, prependBuf_ovf, bytes_ovf, fault_ovf, gen_ovf c₁ _ h.1.2,
        gen_ovf c₂ _ h.2]
  | .mop q os k, _, h => by
      simp only [WCode.noOvf, Bool.and_eq_true] at h
      simp only [gen, mopPre_ovf C x q os h.1, bytes_ovf, gen_ovf k _ h.2]
end

/-! ## K-M2: the one compiler theorem. -/

/-- **K-M2 (`compile_x86_noarith`).** Under `compile_x86`'s hypotheses, a source program with no `int` arithmetic
(`Tm.noArith`): (0) compiles to code with NO OVERFLOW check (main's code and every table body's are the same wherever the
OVERFLOW exit is placed), and (1)–(3) `compile_x86`'s three clauses hold with every OVF disjunct removed; RES (with `ResWhy`)
stays the other exit. It names no program. -/
theorem compile_x86_noarith {lay : Int → W} {σ : VIRL2.Store} {m : WMem} (Γ₀ : Ctx S₂) (Δ₀ : List Bool) (e : Tm₂)
    (τ : Ty₂) (vs : List Atom₂) (ρw₀ : List W)
    (hty : HasType₂ Γ₀ Δ₀ e τ) (hw : Tm.wfB Γ₀.length e = true) (hf : Tm.fnOk e = true) (hok : Tm.ok2 e = true)
    (hlen : vs.length = Γ₀.length) (hg : Good vs) (hT : (lower2T Γ₀ e []).2.length < 2 ^ 64)
    (he : EnvRel (lower2T Γ₀ e []).2 lay σ Γ₀ (vs.map valOf) ρw₀) (hl : Layout σ lay) (hm : MemRel lay σ m)
    {ilen : X86.Op → Nat} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    (hCdef : C = ctxOf ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base)
    (hp : p = lower3 ilen (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (lower2T Γ₀ e []).2 (lower2T Γ₀ e []).1) < 2 ^ 64)
    (hNm : needW (lower2T Γ₀ e []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T Γ₀ e []).2, needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {s : Cpu} (hD : DriverCall L ρw₀ m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live σ lay a → L.live a)
    (hna : Tm.noArith e = true) :
    (∀ x pc, gen (C.withOvf x) pc (lower2T Γ₀ e []).1 = gen C pc (lower2T Γ₀ e []).1 ∧
      ∀ ent ∈ (lower2T Γ₀ e []).2, gen (C.withOvf x) pc ent.2 = gen C pc ent.2) ∧
    (∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm,
      (∃ W', R3 C p L W' (runP p mm s) ∧
        ∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) ∧
    (∀ S, Steps₂ (instL 0 vs e, σ) S → Faults S → ∃ mm,
      (∃ W', R3 C p L W' (runP p mm s) ∧ W'.1 = .fault) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) ∧
    (∀ n S, SrcN n (instL 0 vs e, σ) S → ∃ mm,
      (∃ W', R3 C p L W' (runP p mm s) ∧ n ≤ mm) ∨
      (∃ j Wr, WN (lower2T Γ₀ e []).2 j (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wr ∧ ResWhy L Wr.1 ∧
        ResExit L (runP p mm s))) := by
  have r := lower2T_noOvf Γ₀ e [] hna TblNoOvf.nil
  have hno := lower_noovf Γ₀ e hna ρw₀ m
  have h0 := s2_init Γ₀ Δ₀ e τ (vs.map valOf) ρw₀ hty hw hf hok he hl hm
  have lift := fun {k} {Wf} (hrun : WN (lower2T Γ₀ e []).2 k (.run (lower2T Γ₀ e []).1 ρw₀ [], m) Wf) =>
    lift3 (I₀ := (.run (lowerT e) (vs.map valOf) [], σ)) hCdef hp hC hb hT hNm hNt hL hcanon hretc hstub hD hrip h0 hlive hrun
  obtain ⟨c1, c2, c3⟩ := compile_refines Γ₀ Δ₀ e τ vs ρw₀ hty hw hf hok hlen hg hT he hl hm
  refine ⟨fun x pc => ⟨gen_ovf C x _ pc r.1, fun ent hent => gen_ovf C x _ pc (r.2 ent hent)⟩,
    fun a σ' w hs hw' => ?_, fun S hs hF => ?_, fun n S hn => ?_⟩
  · obtain ⟨k, W', hW, hP⟩ := c1 a σ' w hs hw'
    obtain ⟨mm, ⟨-, hR⟩ | hr⟩ := lift hW
    · exact ⟨mm, .inl ⟨W', hR, hP.resolve_right (hno k W' hW)⟩⟩
    · exact ⟨mm, .inr hr⟩
  · obtain ⟨k, W', hW, hP⟩ := c2 S hs hF
    obtain ⟨mm, ⟨-, hR⟩ | hr⟩ := lift hW
    · exact ⟨mm, .inl ⟨W', hR, hP.resolve_right (hno k W' hW)⟩⟩
    · exact ⟨mm, .inr hr⟩
  · obtain ⟨k, W', hW, hP⟩ := c3 n S hn
    obtain ⟨mm, ⟨hk, hR⟩ | hr⟩ := lift hW
    · exact ⟨mm, .inl ⟨W', hR, by rcases hP with hP | hP; omega; exact absurd hP (hno k W' hW)⟩⟩
    · exact ⟨mm, .inr hr⟩

end S3
