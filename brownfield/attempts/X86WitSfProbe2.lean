/-
  STATUS-vir row 744, a second MEASUREMENT before the pin: bf-553's four `decide` shape tests failed on a missing `open`
  (Brownfield.LoaderB, scaleLay/scaleMem) and never ran. Do bounded `∀ i < n` facts over the buffer's cells close by `decide`
  (plain and +kernel), over the store with and without `⊎ Store.empty`? A failed `decide` is a reading.
-/
import Brownfield.S2B.X86WitZv

namespace Brownfield.SCQ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX

def pbQ : Int := 0x0D000000
def σBQ : Store := ⟨Store.fill ∅ pbQ 0 16, Finmap.singleton (β := fun _ : Int => Nat) pbQ 16⟩
def σQ2 : Store := σZ ⊎ σBQ

def memQ : X86.Mem :=
  (X86.Mem.empty.writeN (scaleLay pbQ) (scaleMem σQ2 (scaleLay pbQ)) 8).writeN (scaleLay pbQ + 8)
    (scaleMem σQ2 (scaleLay pbQ + 8)) 8

theorem tB : ∀ i, i < 16 → (VIRC.cellAddr (scaleLay pbQ) (BitVec.ofNat 64 i)).toNat = 0x68000000 + 8 * i := by decide

theorem tBk : ∀ i, i < 16 → (VIRC.cellAddr (scaleLay pbQ) (BitVec.ofNat 64 i)).toNat = 0x68000000 + 8 * i := by
  decide +kernel

theorem tR : ∀ i, i < 2 → memQ.readN (VIRC.cellAddr (scaleLay pbQ) (BitVec.ofNat 64 i)) 8 =
    scaleMem σQ2 (VIRC.cellAddr (scaleLay pbQ) (BitVec.ofNat 64 i)) := by decide

theorem tRk : ∀ i, i < 2 → memQ.readN (VIRC.cellAddr (scaleLay pbQ) (BitVec.ofNat 64 i)) 8 =
    scaleMem σQ2 (VIRC.cellAddr (scaleLay pbQ) (BitVec.ofNat 64 i)) := by decide +kernel

theorem tRu : ∀ i, i < 2 → memQ.readN (VIRC.cellAddr (scaleLay pbQ) (BitVec.ofNat 64 i)) 8 =
    scaleMem (σQ2 ⊎ Store.empty) (VIRC.cellAddr (scaleLay pbQ) (BitVec.ofNat 64 i)) := by decide

end Brownfield.SCQ
