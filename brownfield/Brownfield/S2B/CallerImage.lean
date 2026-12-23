/-
  Row 1150 (PREDICTIONS-CARES-CALLER-IMAGE): THE CALLER'S INSTRUCTIONS OF ROW 1147 FOUND IN ONE PROGRAM WITH THE COUNT'S CODE AND A NAME WRITER'S (c-ares 1.11.0, CVE-2016-5180). Written by hand; nothing is cut from another file.
  `img3 ilen len q` is ONE program: the caller's sixteen instructions and its call (CallerCode.lean's `callerL len`, for a name of `len` cells), placed at `AH` = 0x2000E0000000, and then the code list of q. `img3U` and `img3C` take for q the two images of row 1143 (the count's code, then one name writer's).
  ON ITS PREMISE (a table of instruction lengths from 1 to 15): `caller_in_img3`: the caller's list stands at `AH` in `img3 ilen len q`, for EVERY q (`CodeAt`, the premise of `caller_called`). `under_in_img3`: at an address under `AH` the image fetches what q fetches. `count_in_img3U`, `writer_in_img3U`, `count_in_img3C`, `writer_in_img3C`: every instruction of the count and of the writer is one of the image, at the same address.
  `ret_canonical` (lengths of at most 15): the address behind the call is canonical. `caller_called_img` (lengths from 1 to 15; l of at most 2^20 cells): `caller_called` at the image: a machine at `AH` that is not stopped, with Lu in the answer cell and l in the name's cells, is after 17 steps OF THE IMAGE the writer's machine at its call. `caller_called_img_closed`: one closed call, on the name `\.`.
  What it does NOT say: that the count's run ends at `AH` or that anything runs from the count through the caller into the writer (ONE RUN of the image is a later row: here the machine at `AH` is a premise, and the writer's run from its call is row 1143's); one image for every name (the name's number of cells is an immediate of the caller: `img3` takes it, so there is one image per length);
  that the image holds NOTHING BUT the three lists (the containments go one way); that the image is the library's (the addresses are this layer's own, and `AH` is this file's choice: above the count's code for a table of lengths of at most 15 (`PKr_range`), under the data of s4/; it is 3.5 GiB above the writer's base and a 5-byte call reaches 2 GiB: the model's call asks only a canonical target, so at this place the caller's call is no call that has bytes); anything of bytes (a program here is a list of (address, instruction) pairs; the size of the caller is bounded by 255 and not computed); that any byte of it ran on a processor.
-/
import Brownfield.S2B.TwoPassImage
import Brownfield.S2B.CallerCode

namespace Brownfield.S2BCImg
open VIRC (W cellAddr)
open Brownfield.S2BRanH (PRu CRu)
open Brownfield.S2BRanK (PKr)

/-! ## 1. The caller's list, placed above the count's code (for a table of lengths of at most 15) -/

/-- The caller's sixteen instructions and its call of the writer's base, as a list to place: the list that `caller_called` asks for, with nothing behind the call. -/
def callerAI (len : Nat) : List S3.AI := (Brownfield.S2BCall.callerL len).map Brownfield.WR.SL.ai ++ S3.AI.callA 0x200000000000 :: []

/-- Where the images put the caller: above the count's code (for a table of lengths of at most 15, no instruction of which starts more than 2^30 above 0x200080000000: `PKr_range`) and under the data of s4/ (from 0x200100000000). -/
def AH : W := 0x2000E0000000

/-- A program that holds the caller's list at `AH` and nothing else. The context is the writer's; only its table of lengths is used. -/
def callerP (ilen : X86.Op → Nat) (len : Nat) : X86.Program := { code := S3.asm (CRu ilen) AH (callerAI len) }

/-- Seventeen instructions: sixteen and the call. -/
theorem callerAI_len (len : Nat) : (callerAI len).length = 17 := by
  rw [callerAI, List.length_append, List.length_map]
  rfl

/-- The caller's list is at most 255 bytes, for every table of lengths of at most 15. -/
theorem caller_bytes {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) : S3.bytes (CRu ilen) (callerAI len) ≤ 15 * 17 := by
  have hC : ∀ o, (CRu ilen).ilen o ≤ 15 := h
  exact Brownfield.BB.bytes_le_of_len hC (callerAI_len len)

/-- **No pair of the caller's list stands under `AH`.** -/
theorem caller_not_under {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) {a : W} (ha : a.toNat < 0x2000E0000000) : ∀ q ∈ (callerP ilen len).code, q.1 ≠ a := by
  rintro ⟨b, i⟩ hq e
  have hb0 : AH.toNat = 0x2000E0000000 := by decide
  have hb := caller_bytes h len
  have h2 := Brownfield.S2BRanS.asm_at_ge (CRu ilen) AH (callerAI len) (by omega) hq
  have e' : b = a := e
  subst e'
  omega

/-! ## 2. The image: the caller's list, then the code list of any program q -/

/-- **The image: the caller's list at `AH`, then the code list of q.** A fetch searches the caller's list first. -/
def img3 (ilen : X86.Op → Nat) (len : Nat) (q : X86.Program) : X86.Program := { code := (callerP ilen len).code ++ q.code }

/-- **THE CALLER IS FOUND IN THE IMAGE.** For every table of lengths from 1 to 15, every length of name and EVERY q: the sixteen instructions and the call stand at `AH` in `img3 ilen len q`. This is the premise `hc` of `caller_called`. -/
theorem caller_in_img3 {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (len : Nat) (q : X86.Program) :
    S3.CodeAt (CRu ilen) (img3 ilen len q) AH (callerAI len) := by
  have hC1 : ∀ o, 1 ≤ (CRu ilen).ilen o := fun o => (h o).1
  have hb := caller_bytes (fun o => (h o).2) len
  have hc : S3.CodeAt (CRu ilen) (callerP ilen len) AH (callerAI len) := S3.codeAt_asm (C := CRu ilen) hC1 AH (callerAI len) (by omega)
  intro j hj
  exact Brownfield.S2BImg.at?_app_left (p := callerP ilen len) (l := q.code) (hc j hj)

/-- **Under `AH` the image fetches what q fetches**: the caller's list is searched first and has no pair there. -/
theorem under_in_img3 {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) (q : X86.Program) {a : W} (ha : a.toNat < 0x2000E0000000) :
    (img3 ilen len q).at? a = q.at? a :=
  Brownfield.S2BImg.at?_app_right (p := callerP ilen len) (l := q.code) (caller_not_under h len ha)

/-- The image of three lists with the name writer compiled WITHOUT checks: the caller, then row 1143's `imgU` (the count's code, then that writer's). -/
def img3U (ilen : X86.Op → Nat) (len : Nat) : X86.Program := img3 ilen len (Brownfield.S2BImg.imgU ilen)

/-- The image of three lists with the name writer compiled WITH checks: the caller, then row 1143's `imgC`. The count's part of both is the lowering without checks. -/
def img3C (ilen : X86.Op → Nat) (len : Nat) : X86.Program := img3 ilen len (Brownfield.S2BImg.imgC ilen)

/-- Every instruction of the count is one of `img3U`, at the same address. -/
theorem count_in_img3U {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) : ∀ a i, (PKr ilen).at? a = some i → (img3U ilen len).at? a = some i := by
  intro a i hi
  have hr := (Brownfield.S2BRanK.PKr_range ilen h hi).2
  exact (under_in_img3 h len (Brownfield.S2BImg.imgU ilen) (a := a) (by omega)).trans (Brownfield.S2BImg.count_in_imgU ilen a i hi)

/-- Every instruction of the name writer without checks is one of `img3U`, at the same address. -/
theorem writer_in_img3U {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) : ∀ a i, (PRu ilen).at? a = some i → (img3U ilen len).at? a = some i := by
  intro a i hi
  have hr := (Brownfield.S2BRanH.PRu_range ilen h hi).2
  exact (under_in_img3 h len (Brownfield.S2BImg.imgU ilen) (a := a) (by omega)).trans (Brownfield.S2BImg.writer_in_imgU h a i hi)

/-- Every instruction of the count is one of `img3C`, at the same address. -/
theorem count_in_img3C {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) : ∀ a i, (PKr ilen).at? a = some i → (img3C ilen len).at? a = some i := by
  intro a i hi
  have hr := (Brownfield.S2BRanK.PKr_range ilen h hi).2
  exact (under_in_img3 h len (Brownfield.S2BImg.imgC ilen) (a := a) (by omega)).trans (Brownfield.S2BImg.count_in_imgC ilen a i hi)

/-- Every instruction of the name writer with checks is one of `img3C`, at the same address. -/
theorem writer_in_img3C {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) : ∀ a i, (Brownfield.S2BRanE.PR ilen).at? a = some i → (img3C ilen len).at? a = some i := by
  intro a i hi
  have hr := (Brownfield.S2BRanE.PR_range ilen h hi).2
  exact (under_in_img3 h len (Brownfield.S2BImg.imgC ilen) (a := a) (by omega)).trans (Brownfield.S2BImg.writer_in_imgC h a i hi)

/-! ## 3. The address behind the call, and the caller's run as a run of the image -/

/-- **The address behind the call is canonical**, for every table of lengths of at most 15: it is at most 245 bytes above `AH`. (Row 1147's page had this as a limit: nothing there showed it.) -/
theorem ret_canonical {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) :
    X86.canonical (AH + BitVec.ofNat 64 (S3.bytes (CRu ilen) ((Brownfield.S2BCall.callerL len).map Brownfield.WR.SL.ai)) + 5) = true := by
  have hC : ∀ o, (CRu ilen).ilen o ≤ 15 := h
  have hl : ((Brownfield.S2BCall.callerL len).map Brownfield.WR.SL.ai).length = 16 := by
    rw [List.length_map]
    rfl
  have hb : S3.bytes (CRu ilen) ((Brownfield.S2BCall.callerL len).map Brownfield.WR.SL.ai) ≤ 15 * 16 := Brownfield.BB.bytes_le_of_len hC hl
  have hB : (BitVec.ofNat 64 (S3.bytes (CRu ilen) ((Brownfield.S2BCall.callerL len).map Brownfield.WR.SL.ai))).toNat = S3.bytes (CRu ilen) ((Brownfield.S2BCall.callerL len).map Brownfield.WR.SL.ai) % 2 ^ 64 := by
    rw [BitVec.toNat_ofNat]
  have hb0 : AH.toNat = 0x2000E0000000 := by decide
  have h5 : (5 : W).toNat = 5 := by decide
  apply Brownfield.canonical_of_lt
  rw [BitVec.toNat_add, BitVec.toNat_add]
  omega

/-- **`caller_called_img`: THE CALLER'S SEVENTEEN STEPS AS STEPS OF THE IMAGE.** For every table of lengths from 1 to 15 and every q: a machine with `rip` at `AH` that is not stopped, has Lu in the answer cell and l in the name's cells (at most 2^20 of them), is after 17 steps of `img3 ilen l.length q` the writer's machine at its call (`Called l Lu R`, R the address behind the call), and its memory is the first machine's with the seven words of `callerMem` written. It is `caller_called` with its premise on the program discharged by `caller_in_img3`. -/
theorem caller_called_img {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (q : X86.Program) {l : List Nat} (hl2 : l.length ≤ 2 ^ 20) {Lu : Nat} {s : X86.Cpu}
    (hs : s.stopped = false) (hrip : s.rip = AH)
    (hans : s.mem.readN 0x200120000000 8 = BitVec.ofNat 64 Lu)
    (hcells : ∀ i : Nat, i < l.length → s.mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)) :
    Brownfield.S2BRan.Called l Lu (s.rip + BitVec.ofNat 64 (S3.bytes (CRu ilen) ((Brownfield.S2BCall.callerL l.length).map Brownfield.WR.SL.ai)) + 5) (X86.runP (img3 ilen l.length q) 17 s) ∧
      (X86.runP (img3 ilen l.length q) 17 s).mem = Brownfield.S2BCall.callerMem l.length (s.rip + BitVec.ofNat 64 (S3.bytes (CRu ilen) ((Brownfield.S2BCall.callerL l.length).map Brownfield.WR.SL.ai)) + 5) s.mem := by
  have hc : S3.CodeAt (CRu ilen) (img3 ilen l.length q) s.rip ((Brownfield.S2BCall.callerL l.length).map Brownfield.WR.SL.ai ++ S3.AI.callA 0x200000000000 :: []) := by
    rw [hrip]
    exact caller_in_img3 h l.length q
  exact Brownfield.S2BCall.caller_called hl2 hs hc hans hcells

/-! ## 4. Closed lines: s4/'s table of lengths, the name `\.` (three cells) -/

-- The caller is found in both images, and the stub's first instruction of the count and of each writer is still fetched at its base.
example : S3.CodeAt (CRu S2BRan.S4.ilen) (img3U S2BRan.S4.ilen 3) AH (callerAI 3) := caller_in_img3 S2BRan.S4.ilen_ok 3 _
example : S3.CodeAt (CRu S2BRan.S4.ilen) (img3C S2BRan.S4.ilen 3) AH (callerAI 3) := caller_in_img3 S2BRan.S4.ilen_ok 3 _
example : (img3U S2BRan.S4.ilen 3).at? 0x200080000000 = some ⟨Brownfield.S2BTwo.stub0, 4⟩ := count_in_img3U (fun o => (S2BRan.S4.ilen_ok o).2) 3 _ _ Brownfield.S2BTwo.PKr_at_base_closed
example : (img3U S2BRan.S4.ilen 3).at? 0x200000000000 = some ⟨Brownfield.S2BTwo.stub0, 4⟩ := writer_in_img3U (fun o => (S2BRan.S4.ilen_ok o).2) 3 _ _ Brownfield.S2BTwo.PRu_at_base_closed
example : (img3C S2BRan.S4.ilen 3).at? 0x200080000000 = some ⟨Brownfield.S2BTwo.stub0, 4⟩ := count_in_img3C (fun o => (S2BRan.S4.ilen_ok o).2) 3 _ _ Brownfield.S2BTwo.PKr_at_base_closed
example : (img3C S2BRan.S4.ilen 3).at? 0x200000000000 = some ⟨Brownfield.S2BTwo.stub0, 4⟩ := writer_in_img3C (fun o => (S2BRan.S4.ilen_ok o).2) 3 _ _ Brownfield.S2BTwo.PR_at_base_closed
example : X86.canonical (AH + BitVec.ofNat 64 (S3.bytes (CRu S2BRan.S4.ilen) ((Brownfield.S2BCall.callerL 3).map Brownfield.WR.SL.ai)) + 5) = true := ret_canonical (fun o => (S2BRan.S4.ilen_ok o).2) 3

/-- CallerCode.lean's machine `cpuC` with `rip` at `AH`: TwoPass.lean's `cpu2` (the name `\.` in three cells; a PATTERN in the fourth argument cell) and a 2 in the answer cell, which is what the count's run leaves there for `\.`. -/
def cpuH : X86.Cpu := { Brownfield.S2BTwo.cpu2 with rip := AH, mem := Brownfield.S2BTwo.cpu2.mem.writeN 0x200120000000 2 8 }

/-- The address behind the call in the image, for the name of `cpuH`. -/
def retH : W := cpuH.rip + BitVec.ofNat 64 (S3.bytes (CRu S2BRan.S4.ilen) ((Brownfield.S2BCall.callerL ([92, 46] ++ 0 :: [] : List Nat).length).map Brownfield.WR.SL.ai)) + 5

/-- **The caller on `\.`, run IN THE IMAGE OF THREE LISTS (the writer without checks).** Before it the fourth argument cell holds a pattern. After 17 steps of `img3U` the machine is the writer's machine at its call, with a buffer of 2 cells, and the fourth argument cell holds 2: the word that stood in the answer cell. -/
theorem caller_called_img_closed : cpuH.mem.readN 0x2001000FFFF8 8 = 0xA5A5A5A5A5A5A5A5 ∧
    Brownfield.S2BRan.Called ([92, 46] ++ 0 :: []) 2 retH (X86.runP (img3U S2BRan.S4.ilen ([92, 46] ++ 0 :: [] : List Nat).length) 17 cpuH) ∧
    (X86.runP (img3U S2BRan.S4.ilen ([92, 46] ++ 0 :: [] : List Nat).length) 17 cpuH).mem.readN 0x2001000FFFF8 8 = 2 := by
  have h := (caller_called_img (ilen := S2BRan.S4.ilen) S2BRan.S4.ilen_ok (Brownfield.S2BImg.imgU S2BRan.S4.ilen) (l := [92, 46] ++ 0 :: []) (by decide) (Lu := 2) (s := cpuH) (by decide) rfl
    Brownfield.S2BCall.ansC Brownfield.S2BCall.cellsC).1
  exact ⟨by decide +kernel, h, h.arg3⟩

end Brownfield.S2BCImg

#print axioms Brownfield.S2BCImg.caller_in_img3
#print axioms Brownfield.S2BCImg.under_in_img3
#print axioms Brownfield.S2BCImg.count_in_img3U
#print axioms Brownfield.S2BCImg.writer_in_img3U
#print axioms Brownfield.S2BCImg.count_in_img3C
#print axioms Brownfield.S2BCImg.writer_in_img3C
#print axioms Brownfield.S2BCImg.ret_canonical
#print axioms Brownfield.S2BCImg.caller_called_img
#print axioms Brownfield.S2BCImg.caller_called_img_closed
