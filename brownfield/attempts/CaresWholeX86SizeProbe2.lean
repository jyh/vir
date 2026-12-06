/-
  STATUS-vir row 799 ADDENDUM 1 (PREDICTIONS-CARES-WHOLE-X86-SIZE), the second log of the bound. bf-767 aborted (EXIT=134) with
  `deep recursion … at 'interpreter'` inside `S3.ctxOfU` → `bodyAddrs` → `S3.bytes`: `List.sum` (a right fold) over one body's
  code of at least 1,290,362 instructions. This probe measures the same quantities by STACK-SAFE folds: per piece (stub, the
  three exits, main, each table body) the instruction count (`List.length`) and the byte sum (`List.foldl` over `AI.size`), at
  ctxOfB's own sizing context C0 (S3-E: no size depends on an address, so every piece is generated at pc 0). The control:
  adler's pieces must sum to 973,681, X86WitAdj's `bytesAdj_eq`. The typed-lift definitions are probe 1's, carried verbatim
  by a script. Nothing here is a theorem.
-/
import Brownfield.S2B.X86WitAd
import Brownfield.S2B.X86Avj
import Brownfield.CaresWholeWjProbe

namespace Brownfield.SCWX
open VIRC VIRL1 VIRL2 Brownfield.S2BS
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_call, CAP_buflenp, CAP_bufp, CAP_name]`, four caps. -/
def Γwh : Ctx S₂ := [tcap, tcap, tcap, tcap]

/-- The fix's argument tuple, under the five `ofInt` binds. -/
def whArg : Atom₂ :=
  match WJ.eWj 0 0 0 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.app _ x))))) => x
  | _ => .const .unit

def whTa : Ty₂ :=
  (inferA (.base (.bits .w32) :: .base (.bits .w32) :: .base (.bits .w16) :: .base (.bits .w32) :: .base (.bits .w32) :: Γwh)
    whArg).getD tunit
def whTr : Ty₂ := .base (.bits .w32)

def eTyWh (dnsclass type id rd max_udp_size : Int) : Tm₂ := retypeT (whTa, whTr) Γwh (WJ.eWj dnsclass type id rd max_udp_size)

/-- ctxOfB's sizing context C0, field for field (s3/S3/Lower3.lean, `ctxOfB`), at ilen15, unchecked (ctxOfU's `false`). -/
def C0of (tbl : Table) : S3.Ctx3 :=
  { ilen := ilen15, chk := false, fault := 0, ovf := 0, res := 0, body := fun _ => 0,
    fix := fun i => (tbl[i]?.map (·.1)).getD false, tblLen := tbl.length }

/-- A piece's instruction count and byte sum, both by tail-recursive folds. -/
def lenSum (C : S3.Ctx3) (l : List S3.AI) : Nat × Nat := (l.length, l.foldl (fun acc i => acc + S3.AI.size C i) 0)

/-- (stub + exits, main, each table body), each as (instructions, bytes). -/
def pieces (Γ : Ctx S₂) (e : Tm₂) : (Nat × Nat) × (Nat × Nat) × List (Nat × Nat) :=
  let tbl := (lower2T Γ e []).2
  let C0 := C0of tbl
  let fixed := S3.entryStub 0 ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes
  (lenSum C0 fixed, lenSum C0 (S3.gen C0 0 (lower2T Γ e []).1), tbl.map (fun x => lenSum C0 (S3.gen C0 0 x.2)))

/-- The total bytes of a `pieces` result. -/
def total (p : (Nat × Nat) × (Nat × Nat) × List (Nat × Nat)) : Nat :=
  p.1.2 + p.2.1.2 + p.2.2.foldl (fun acc x => acc + x.2) 0

end Brownfield.SCWX

open Brownfield.SCWX VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (pieces Γaj (eTyAj 1 ((2 : Nat) : Int)), total (pieces Γaj (eTyAj 1 ((2 : Nat) : Int))))

open Brownfield.SCWX VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (pieces Γwh (eTyWh 1 1 4660 1 1280), total (pieces Γwh (eTyWh 1 1 4660 1 1280)))
