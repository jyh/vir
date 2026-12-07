/-
  STATUS-vir row 842, PREDICTIONS-DN-H §1: the PROBE (a measurement; no claim rests on it). Two questions before any pin:
  (Q1) do the derived DecidableEq instances (Brownfield/IRDecEq.lean) REDUCE in the kernel, on small terms and on real IR states?
  (Q2) where does Lean's IR run of v1.1.1 at D3 (census T2) enter its cycle, and what is the period (Floyd, by #eval)?
  Plus: Fragment.ok at D3 for both terms, and the step at which v1.1.2's IR run finishes (its control's fuel).
-/
import Brownfield.IRDecEq
import Brownfield.RefuteDnExpand
import Brownfield.DnExpandWitH

namespace Brownfield.DNHP
open VIRC VIRL1 VIRL2
open Brownfield.DNJ (e_v1 e_v2)
open Brownfield.DNR (wst2 eD retOf)
open Brownfield.DNW

/-! ## Q1: kernel reduction of the derived instances, small terms (true and false each) -/
example : (Code.letOp .load [.var 0, .const (.int 1)] (.ret (.var 0)) : Code)
    = Code.letOp .load [.var 0, .const (.int 1)] (.ret (.var 0)) := by decide +kernel
example : ¬ ((Code.letOp .load [.var 0, .const (.int 1)] (.ret (.var 0)) : Code)
    = Code.letOp .load [.var 0, .const (.int 2)] (.ret (.var 0))) := by decide +kernel
example : (St.run (.app (.var 0) (.var 1)) [.const (.int 3), .code true (.ret (.var 0))] [] : St)
    = St.run (.app (.var 0) (.var 1)) [.const (.int 3), .code true (.ret (.var 0))] [] := by decide +kernel
example : wst2 msgD3 destD3 bBD3 bDD3 = wst2 msgD3 destD3 bBD3 bDD3 := by decide +kernel
example : ¬ (wst2 msgD3 destD3 bBD3 bDD3 = wst2 msgD1 destD1 bBD1 bDD1) := by decide +kernel

/-- The start of v1.1.1's IR run at D3. -/
def s3v1 : St × Store := (.run (lowerT (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3)) [] [], wst2 msgD3 destD3 bBD3 bDD3)
def s3v2 : St × Store := (.run (lowerT (eD (e_v2 endD3 srcD3 spaceD3) bBD3 bDD3)) [] [], wst2 msgD3 destD3 bBD3 bDD3)

/-! ## Q1 at scale: a real IR state after 300 steps, compared with itself by the kernel (both sides computed) -/
set_option maxRecDepth 200000 in
example : runIR 300 s3v1 = runIR 300 s3v1 := by decide +kernel

/-! ## Fragment.ok at D3 -/
#eval (Fragment.ok (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3), Fragment.ok (eD (e_v2 endD3 srcD3 spaceD3) bBD3 bDD3))

/-! ## Q2: Floyd's cycle finding on the IR run (a stopped state maps to itself; reported separately) -/
def f (s : St × Store) : St × Store := (stepIR s).getD s

def fN : Nat → St × Store → St × Store
  | 0, s => s
  | n + 1, s => fN n (f s)

/-- Phase 1: tortoise at i, hare at 2i, until they meet (fuel-bounded). -/
def meet : Nat → Nat → St × Store → St × Store → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, i, t, h => if t = h then some i else meet fuel (i + 1) (f t) (f (f h))

/-- Phase 2: μ, the first index on the cycle. -/
def mu : Nat → Nat → St × Store → St × Store → Option (Nat × (St × Store))
  | 0, _, _, _ => none
  | fuel + 1, i, t, h => if t = h then some (i, t) else mu fuel (i + 1) (f t) (f h)

/-- Phase 3: λ, the period. -/
def lam : Nat → Nat → St × Store → St × Store → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, i, c, h => if c = h then some i else lam fuel (i + 1) c (f h)

def floyd (s₀ : St × Store) (fuel : Nat) : String :=
  match meet fuel 1 (f s₀) (f (f s₀)) with
  | none => "no meeting within fuel"
  | some i =>
    match mu fuel 0 s₀ (fN i s₀) with
    | none => s!"met at {i}; no mu within fuel"
    | some (m, c) =>
      match lam fuel 1 c (f c) with
      | none => s!"met at {i}; mu {m}; no lambda within fuel"
      | some l => s!"met at {i}; MU {m}; LAMBDA {l}; stepIR at mu isSome={(stepIR c).isSome}; " ++
          s!"runIR (mu+lambda) = runIR mu: {decide (runIR (m + l) s₀ = runIR m s₀)}; " ++
          s!"stepIR isSome on every state of the period: {(List.range l).all fun j => (stepIR (fN j c)).isSome}"

#eval floyd s3v1 20000

/-- The first n at which the run has no step (a finished or stuck run), within fuel. -/
def stopAt : Nat → Nat → St × Store → Option Nat
  | 0, _, _ => none
  | fuel + 1, i, s => match stepIR s with
    | none => some i
    | some s' => stopAt fuel (i + 1) s'

#eval (stopAt 20000 0 s3v1, stopAt 20000 0 s3v2, retOf (runIR 4000 s3v2))

end Brownfield.DNHP
