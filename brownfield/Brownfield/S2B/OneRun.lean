/-
  Row 1151 (PREDICTIONS-CARES-ONE-RUN): THE TWO PASSES OF `ares_create_query` IN c-ares 1.11.0 (CVE-2016-5180) AS ONE RUN OF ONE PROGRAM: the compiled count (in both images the lowering WITHOUT checks, `S3.lower3u`), then the caller's sixteen instructions and its call (row 1147), then the compiled name writer, with no function of Lean between them. Written by hand; nothing is cut from another file.
  The program is row 1150's image of three lists: `img3U ilen len` (the caller's list at `AH`, the count's code, the writer's compiled WITHOUT checks) and `img3C ilen len` (the writer compiled WITH checks), `len` the name's number of cells.
  ON THEIR PREMISES (a table of instruction lengths from 1 to 15; a name nm without a NUL that is on the bug, `endsEscL`; any bytes r behind its NUL; under 2^20 cells together; a machine s at the count's call, `CalledK`, WHOSE RETURN ADDRESS CELL HOLDS `AH`), `one_run_u` and `one_run_c` give numbers n1 and n2 with:
  after n1 steps of the image the machine is not stopped, at `AH`, with `cntL nm` in the answer cell; after 17 more it is the writer's machine at its call (`Called`), with a buffer of `cntL nm` cells and the return address `retA` (the address behind the caller's call); after n2 more it is not stopped and at `retA`.
  Without checks: the status of a normal return, the answer `cntL nm + 1`, the bytes of the specification in the buffer, a 0 in the ONE cell behind it, and the M cells behind that one (M any number from 1 to 2^20) as they were in s. With checks: the status FAULT, and the cell behind the buffer as it was in s.
  Every clause is about `X86.runP` of the ONE image from s: at n1, at n1 + 17, at n1 + 17 + n2. Neither `glueC` nor `atW` nor `atI` stands in a statement of this file.
  What it does NOT say: one image for every name (`len` is an immediate of the caller: one image per length of name); that the machine at the count's call is reached by any run (it is a premise, and so is `AH` in its return address cell; the caller's list is the code BETWEEN the passes; that no instruction of the image calls the count's base is read from the definitions and is no theorem: the caller's one call goes to the writer's base, and the compiled codes hold calls of their own, into their own lists); how many steps n1 and n2 are, or that the run is at `AH` or at the writer's base only once;
  what the image holds at `retA` (the caller's list ends with its call: nothing here says that an instruction stands behind it, or that none does), so nothing of a step after n1 + 17 + n2; anything of the registers at the end but the stack pointer; that the image is the library's (the caller is written by hand for s4/'s layout, the buffer stands at a constant address and nothing is allocated);
  anything of bytes (a program is a list of (address, instruction) pairs); that the caller's call has bytes at this place (`AH` is 3.5 GiB above the writer's base and a 5-byte call reaches 2 GiB; the model's call asks only a canonical target: row 1155 prices a caller within reach); that any byte ran on a processor; anything of a name that is not on the bug.
-/
import Brownfield.S2B.CallerImage

namespace Brownfield.S2BOne
open VIRC (W cellAddr)
open Brownfield.CS (enc)
open Brownfield.CR (endsEscL cntL enc_on on_dot cnt_dot)
open Brownfield.S2BRan (Called)
open Brownfield.S2BRanE (encDot)
open Brownfield.S2BRanH (PRu CRu)
open Brownfield.S2BRanK (PKr CalledK)
open Brownfield.S2BRanKF (kv_ran_frame)
open Brownfield.S2BRanS (wv_own_size enc_le2)
open Brownfield.S2BTwo (buf_cell cpu2)
open Brownfield.S2BImg (runP_sub imgU imgC)
open Brownfield.S2BCImg (AH img3 img3U img3C count_in_img3U writer_in_img3U count_in_img3C writer_in_img3C ret_canonical caller_called_img)
open Brownfield.S2BCall (callerL callerMem callerMem_over)

/-! ## 1. The address behind the caller's call, and three small facts -/

/-- **The address behind the caller's call in the image**, for a name of `len` cells: `AH`, the bytes of the sixteen, and the 5 bytes of the call. It is where the writer comes back to. (The 5 is the assembler's length of a call: `S3.AI.size`, and the `len` that `S3.AI.toInstr` gives the model's instruction; at this place a call of 5 bytes does not reach the writer's base: see the header.) -/
def retA (ilen : X86.Op → Nat) (len : Nat) : W :=
  AH + BitVec.ofNat 64 (S3.bytes (CRu ilen) ((callerL len).map Brownfield.WR.SL.ai)) + 5

/-- `retA` is canonical (CallerImage.lean's `ret_canonical`). -/
theorem retA_can {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) : X86.canonical (retA ilen len) = true := ret_canonical h len

/-- `AH` is canonical. -/
theorem AH_can : X86.canonical AH = true := Brownfield.canonical_of_lt (by decide)

/-- Three runs in a row are one run of the sum of their steps. -/
theorem runP_3 (p : X86.Program) (a b c : Nat) (s : X86.Cpu) : X86.runP p (a + b + c) s = X86.runP p c (X86.runP p b (X86.runP p a s)) := by
  rw [X86.runP_add, X86.runP_add]

/-- **The caller's seven writes leave every cell from the buffer's address on**, up to 2^32 cells: the buffer stands above the highest of the seven words. -/
theorem callerMem_buf (len : Nat) (R : W) (m : X86.Mem) {i : Nat} (hi : i < 2 ^ 32) :
    (callerMem len R m).readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = m.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
  have h := buf_cell hi
  exact callerMem_over _ _ _ (by omega) (by omega)

/-! ## 2. The three runs, each as a run of a program that holds its code -/

/-- **The count's run, in ANY program p that holds the count's code, from a machine whose return address cell holds `AH`:** `kv_ran_frame`, carried into p by `runP_sub`. The machine comes back not stopped, AT `AH`, with `cntL nm` in the answer cell, the name's cells as they were, and the B cells from the buffer's address as they were in s. -/
theorem count_ran {p : X86.Program} {ilen : X86.Op → Nat} (hsub : ∀ a i, (PKr ilen).at? a = some i → p.at? a = some i) (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15)
    (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256) (hl2 : (nm ++ 0 :: r).length ≤ 2 ^ 20) (hK : cntL nm < 2 ^ 31)
    (B : Nat) (hB : 0 < B) (hB2 : B ≤ 2 ^ 32) {s : X86.Cpu} (h : CalledK (nm ++ 0 :: r) AH s) :
    ∃ n, (X86.runP p n s).stopped = false ∧ (X86.runP p n s).rip = AH ∧
      (X86.runP p n s).mem.readN 0x200120000000 8 = BitVec.ofNat 64 (cntL nm) ∧
      (∀ i : Nat, i < (nm ++ 0 :: r).length → (X86.runP p n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((nm ++ 0 :: r).getD i 0)) ∧
      ∀ i : Nat, i < B → (X86.runP p n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
  obtain ⟨n, a1, a2, -, -, a5, a6, a7⟩ := kv_ran_frame hlen nm r h0 hr hl2 hK B hB hB2 AH_can h
  have e : X86.runP p n s = X86.runP (PKr ilen) n s := runP_sub hsub n s a1
  refine ⟨n, ?_⟩
  rw [e]
  refine ⟨a1, ?_, a5, a6, a7⟩
  exact a2

/-- **The caller's seventeen steps in the image of three lists, from a machine at `AH`** (`caller_called_img`, with `AH` written for the machine's `rip`): the writer's machine at its call, with the return address `retA`, and its memory is the first machine's with the seven words of `callerMem` written. -/
theorem caller_ran {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (q : X86.Program) {l : List Nat} (hl2 : l.length ≤ 2 ^ 20) {Lu : Nat} {t : X86.Cpu}
    (hs : t.stopped = false) (hrip : t.rip = AH)
    (hans : t.mem.readN 0x200120000000 8 = BitVec.ofNat 64 Lu)
    (hcells : ∀ i : Nat, i < l.length → t.mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)) :
    Called l Lu (retA ilen l.length) (X86.runP (img3 ilen l.length q) 17 t) ∧
      (X86.runP (img3 ilen l.length q) 17 t).mem = callerMem l.length (retA ilen l.length) t.mem := by
  have h1 := caller_called_img h q hl2 hs hrip hans hcells
  rw [hrip] at h1
  exact h1

/-- `caller_ran` at the image without checks. -/
theorem caller_ran_u {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {l : List Nat} (hl2 : l.length ≤ 2 ^ 20) {Lu : Nat} {t : X86.Cpu}
    (hs : t.stopped = false) (hrip : t.rip = AH)
    (hans : t.mem.readN 0x200120000000 8 = BitVec.ofNat 64 Lu)
    (hcells : ∀ i : Nat, i < l.length → t.mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)) :
    Called l Lu (retA ilen l.length) (X86.runP (img3U ilen l.length) 17 t) ∧
      (X86.runP (img3U ilen l.length) 17 t).mem = callerMem l.length (retA ilen l.length) t.mem :=
  caller_ran h (imgU ilen) hl2 hs hrip hans hcells

/-- `caller_ran` at the image with checks. -/
theorem caller_ran_c {ilen : X86.Op → Nat} (h : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) {l : List Nat} (hl2 : l.length ≤ 2 ^ 20) {Lu : Nat} {t : X86.Cpu}
    (hs : t.stopped = false) (hrip : t.rip = AH)
    (hans : t.mem.readN 0x200120000000 8 = BitVec.ofNat 64 Lu)
    (hcells : ∀ i : Nat, i < l.length → t.mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)) :
    Called l Lu (retA ilen l.length) (X86.runP (img3C ilen l.length) 17 t) ∧
      (X86.runP (img3C ilen l.length) 17 t).mem = callerMem l.length (retA ilen l.length) t.mem :=
  caller_ran h (imgC ilen) hl2 hs hrip hans hcells

/-- **The writer WITHOUT checks, run in the image `img3U ilen len`, from the writer's machine at its call with a buffer of `cntL nm` cells:** the first half of `wv_own_size`, carried into the image by `runP_sub`. -/
theorem writer_ran_u {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (len : Nat) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length < 2 ^ 20) (hon : endsEscL nm) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {R : W} (hR : X86.canonical R = true) {t : X86.Cpu} (h : Called (nm ++ 0 :: r) (cntL nm) R t) :
    ∃ n, ((X86.runP (img3U ilen len) n t).stopped = false ∧ (X86.runP (img3U ilen len) n t).rip = R ∧ (X86.runP (img3U ilen len) n t).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (img3U ilen len) n t).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (img3U ilen len) n t).mem.readN 0x200120000000 8 = BitVec.ofNat 64 (cntL nm + 1) ∧
      (∀ i : Nat, i < cntL nm → (X86.runP (img3U ilen len) n t).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
      (X86.runP (img3U ilen len) n t).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 = 0 ∧
      ∀ i : Nat, cntL nm < i → i ≤ cntL nm + M → (X86.runP (img3U ilen len) n t).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = t.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
  obtain ⟨⟨n, b1, b2, b3, b4, b5, b6⟩, -⟩ := wv_own_size hlen nm r h0 hr hl2 hon M hM hM2 hR h
  have e : X86.runP (img3U ilen len) n t = X86.runP (PRu ilen) n t := runP_sub (writer_in_img3U (fun o => (hlen o).2) len) n t b1.1
  refine ⟨n, ?_⟩
  rw [e]
  exact ⟨b1, b2, b3, b4, b5, b6⟩

/-- **The writer WITH checks, run in the image `img3C ilen len`, from the writer's machine at its call with a buffer of `cntL nm` cells:** the second half of `wv_own_size`, carried into the image by `runP_sub`. -/
theorem writer_ran_c {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (len : Nat) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length < 2 ^ 20) (hon : endsEscL nm)
    {R : W} (hR : X86.canonical R = true) {t : X86.Cpu} (h : Called (nm ++ 0 :: r) (cntL nm) R t) :
    ∃ n, ((X86.runP (img3C ilen len) n t).stopped = false ∧ (X86.runP (img3C ilen len) n t).rip = R ∧ (X86.runP (img3C ilen len) n t).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (img3C ilen len) n t).mem.readN 0x200130000000 8 = 1 ∧
      (X86.runP (img3C ilen len) n t).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 = t.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 := by
  obtain ⟨-, n, c1, c2, c3⟩ := wv_own_size hlen nm r h0 hr hl2 hon 1 (by decide) (by decide) hR h
  have e : X86.runP (img3C ilen len) n t = X86.runP (Brownfield.S2BRanE.PR ilen) n t := runP_sub (writer_in_img3C (fun o => (hlen o).2) len) n t c1.1
  refine ⟨n, ?_⟩
  rw [e]
  exact ⟨c1, c2, c3⟩

/-! ## 3. The one run -/

/-- **`one_run_u`: THE COUNT OF c-ares 1.11.0, ITS CALLER'S SEVENTEEN INSTRUCTIONS AND ITS NAME WRITER WITHOUT CHECKS AS ONE RUN OF ONE PROGRAM, FOR EVERY NAME ON THE BUG OF CVE-2016-5180.** nm is any list of bytes without a NUL that is `endsEscL`, r any bytes behind its NUL, under 2^20 cells together; `ilen` is any table of lengths from 1 to 15; s is a machine at the count's call (`CalledK`) whose return address cell holds `AH`, where the image has the caller. The program is `img3U ilen (nm ++ 0 :: r).length`.
Then there are n1 and n2 with: after n1 steps the machine is not stopped, at `AH`, with `cntL nm` in the answer cell. After n1 + 17 steps it is the writer's machine at its call, with a buffer of `cntL nm` cells and the return address `retA`. After n1 + 17 + n2 steps it is not stopped, at `retA`, with the stack pointer above the return address, the status of a normal return and the answer `cntL nm + 1`: the bytes of the specification fill the buffer, the ONE cell behind it holds a 0, and the M cells behind that one hold what they held in s (M is any number from 1 to 2^20). -/
theorem one_run_u {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length < 2 ^ 20) (hon : endsEscL nm) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20) {s : X86.Cpu} (h : CalledK (nm ++ 0 :: r) AH s) :
    ∃ n1 n2, ((X86.runP (img3U ilen (nm ++ 0 :: r).length) n1 s).stopped = false ∧ (X86.runP (img3U ilen (nm ++ 0 :: r).length) n1 s).rip = AH ∧
        (X86.runP (img3U ilen (nm ++ 0 :: r).length) n1 s).mem.readN 0x200120000000 8 = BitVec.ofNat 64 (cntL nm)) ∧
      Called (nm ++ 0 :: r) (cntL nm) (retA ilen (nm ++ 0 :: r).length) (X86.runP (img3U ilen (nm ++ 0 :: r).length) (n1 + 17) s) ∧
      ((X86.runP (img3U ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).stopped = false ∧ (X86.runP (img3U ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).rip = retA ilen (nm ++ 0 :: r).length ∧
        (X86.runP (img3U ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (img3U ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (img3U ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).mem.readN 0x200120000000 8 = BitVec.ofNat 64 (cntL nm + 1) ∧
      (∀ i : Nat, i < cntL nm → (X86.runP (img3U ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
      (X86.runP (img3U ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 = 0 ∧
      ∀ i : Nat, cntL nm < i → i ≤ cntL nm + M →
        (X86.runP (img3U ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
  obtain ⟨e1, -, -⟩ := enc_on nm hon
  have hN := enc_le2 nm
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hK : cntL nm < 2 ^ 31 := by omega
  obtain ⟨n1, a1, a2, a5, a6, a7⟩ := count_ran (count_in_img3U (fun o => (hlen o).2) (nm ++ 0 :: r).length) hlen nm r h0 hr (Nat.le_of_lt hl2) hK (cntL nm + M + 1) (by omega) (by omega) h
  obtain ⟨c1, c2⟩ := caller_ran_u hlen (Nat.le_of_lt hl2) a1 a2 a5 a6
  obtain ⟨n2, b1, b2, b3, b4, b5, b6⟩ := writer_ran_u hlen (nm ++ 0 :: r).length nm r h0 hr hl2 hon M hM hM2 (retA_can (fun o => (hlen o).2) (nm ++ 0 :: r).length) c1
  refine ⟨n1, n2, ⟨a1, a2, a5⟩, ?_, ?_⟩
  · rw [X86.runP_add]
    exact c1
  · rw [runP_3]
    refine ⟨b1, b2, b3, b4, b5, fun i h1 h2 => ?_⟩
    have k1 := b6 i (by omega) (by omega)
    have k2 : (X86.runP (img3U ilen (nm ++ 0 :: r).length) 17 (X86.runP (img3U ilen (nm ++ 0 :: r).length) n1 s)).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 =
        (X86.runP (img3U ilen (nm ++ 0 :: r).length) n1 s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
      rw [c2]
      exact callerMem_buf _ _ _ (by omega)
    exact (k1.trans k2).trans (a7 i (by omega))

/-- **`one_run_c`: THE RUN OF THE OTHER IMAGE, WITH THE NAME WRITER COMPILED WITH CHECKS (status FAULT).** The premises are `one_run_u`'s without M. The program is `img3C ilen (nm ++ 0 :: r).length`, another program with its own n1 and n2: no theorem says that the two images are at one machine after n1 + 17 steps. The count's clauses and the caller's are `one_run_u`'s; after n1 + 17 + n2 steps the machine is not stopped, at `retA`, with the status FAULT, and the cell behind the buffer holds what it held in s. -/
theorem one_run_c {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length < 2 ^ 20) (hon : endsEscL nm) {s : X86.Cpu} (h : CalledK (nm ++ 0 :: r) AH s) :
    ∃ n1 n2, ((X86.runP (img3C ilen (nm ++ 0 :: r).length) n1 s).stopped = false ∧ (X86.runP (img3C ilen (nm ++ 0 :: r).length) n1 s).rip = AH ∧
        (X86.runP (img3C ilen (nm ++ 0 :: r).length) n1 s).mem.readN 0x200120000000 8 = BitVec.ofNat 64 (cntL nm)) ∧
      Called (nm ++ 0 :: r) (cntL nm) (retA ilen (nm ++ 0 :: r).length) (X86.runP (img3C ilen (nm ++ 0 :: r).length) (n1 + 17) s) ∧
      ((X86.runP (img3C ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).stopped = false ∧ (X86.runP (img3C ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).rip = retA ilen (nm ++ 0 :: r).length ∧
        (X86.runP (img3C ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (img3C ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).mem.readN 0x200130000000 8 = 1 ∧
      (X86.runP (img3C ilen (nm ++ 0 :: r).length) (n1 + 17 + n2) s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 := by
  obtain ⟨e1, -, -⟩ := enc_on nm hon
  have hN := enc_le2 nm
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hK : cntL nm < 2 ^ 31 := by omega
  obtain ⟨n1, a1, a2, a5, a6, a7⟩ := count_ran (count_in_img3C (fun o => (hlen o).2) (nm ++ 0 :: r).length) hlen nm r h0 hr (Nat.le_of_lt hl2) hK (cntL nm + 1) (by omega) (by omega) h
  obtain ⟨c1, c2⟩ := caller_ran_c hlen (Nat.le_of_lt hl2) a1 a2 a5 a6
  obtain ⟨n2, b1, b2, b3⟩ := writer_ran_c hlen (nm ++ 0 :: r).length nm r h0 hr hl2 hon (retA_can (fun o => (hlen o).2) (nm ++ 0 :: r).length) c1
  refine ⟨n1, n2, ⟨a1, a2, a5⟩, ?_, ?_⟩
  · rw [X86.runP_add]
    exact c1
  · rw [runP_3]
    refine ⟨b1, b2, ?_⟩
    have k2 : (X86.runP (img3C ilen (nm ++ 0 :: r).length) 17 (X86.runP (img3C ilen (nm ++ 0 :: r).length) n1 s)).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 =
        (X86.runP (img3C ilen (nm ++ 0 :: r).length) n1 s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 := by
      rw [c2]
      exact callerMem_buf _ _ _ (by omega)
    exact (b3.trans k2).trans (a7 (cntL nm) (by omega))

/-! ## 4. Closed calls: s4/'s table of lengths, the name `\.` (three cells), on a machine as TwoPass.lean's `cpu2` with `AH` in its return address cell -/

/-- TwoPass.lean's machine `cpu2` (the name `\.` in three cells, `rip` at the count's code, a PATTERN in the fourth argument cell and in the cells from the buffer's address), with `AH` in the return address cell, where `cpu2` holds 0x500000. -/
def cpuA : X86.Cpu := { cpu2 with mem := cpu2.mem.writeN 0x2001100FFFF8 AH 8 }

/-- `cpuA` is a machine at the count's call whose return address cell holds `AH`. -/
theorem calledA : CalledK ([92, 46] ++ 0 :: []) AH cpuA where
  stopped := by decide
  rip := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide +kernel
  envLow := by decide +kernel
  stkLow := by decide +kernel
  arg0 := by decide +kernel
  arg1 := by decide +kernel
  cells := by decide +kernel

/-- The image without checks for the name of `cpuA` (three cells), at s4/'s table of lengths. -/
def imgA : X86.Program := img3U S2BRan.S4.ilen ([92, 46] ++ 0 :: [] : List Nat).length

/-- The image with checks for the name of `cpuA`, at s4/'s table of lengths. -/
def imgB : X86.Program := img3C S2BRan.S4.ilen ([92, 46] ++ 0 :: [] : List Nat).length

/-- The address behind the caller's call in both. -/
def retU : W := retA S2BRan.S4.ilen ([92, 46] ++ 0 :: [] : List Nat).length

/-- **The one run on `\.`, the writer without checks.** Before it the fourth argument cell, the cell behind a buffer of two (0x200300001010) and the cell behind that one hold a pattern, and the answer cell 0. After n1 steps of `imgA` the machine is at `AH` with 2 in the answer cell; after 17 more it is at the writer's base and the fourth argument cell holds 2; after n2 more it is not stopped and at `retU`, with a normal return and the answer 3: the buffer holds 1 and 46, the cell behind it a 0, the cell behind that one its pattern. -/
theorem one_run_u_closed : (cpuA.mem.readN 0x2001000FFFF8 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuA.mem.readN 0x200120000000 8 = 0 ∧
      cpuA.mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuA.mem.readN 0x200300001018 8 = 0xA5A5A5A5A5A5A5A5) ∧
    ∃ n1 n2, ((X86.runP imgA n1 cpuA).stopped = false ∧ (X86.runP imgA n1 cpuA).rip = AH ∧ (X86.runP imgA n1 cpuA).mem.readN 0x200120000000 8 = 2) ∧
      ((X86.runP imgA (n1 + 17) cpuA).rip = 0x200000000000 ∧ (X86.runP imgA (n1 + 17) cpuA).mem.readN 0x2001000FFFF8 8 = 2) ∧
      ((X86.runP imgA (n1 + 17 + n2) cpuA).stopped = false ∧ (X86.runP imgA (n1 + 17 + n2) cpuA).rip = retU) ∧
      (X86.runP imgA (n1 + 17 + n2) cpuA).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP imgA (n1 + 17 + n2) cpuA).mem.readN 0x200120000000 8 = 3 ∧
      (X86.runP imgA (n1 + 17 + n2) cpuA).mem.readN 0x200300001000 8 = 1 ∧
      (X86.runP imgA (n1 + 17 + n2) cpuA).mem.readN 0x200300001008 8 = 46 ∧
      (X86.runP imgA (n1 + 17 + n2) cpuA).mem.readN 0x200300001010 8 = 0 ∧
      (X86.runP imgA (n1 + 17 + n2) cpuA).mem.readN 0x200300001018 8 = 0xA5A5A5A5A5A5A5A5 := by
  obtain ⟨n1, n2, ⟨a1, a2, a5⟩, c1, b1, b2, b3, b4, b5, b6⟩ :=
    one_run_u S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) on_dot 1 (by decide) (by decide) calledA
  rw [cnt_dot] at a5 c1 b3 b4 b5 b6
  rw [encDot] at b4
  have p2 : cpuA.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 2)) 8 = 0xA5A5A5A5A5A5A5A5 := by decide +kernel
  have p3 : cpuA.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 3)) 8 = 0xA5A5A5A5A5A5A5A5 := by decide +kernel
  exact ⟨⟨by decide +kernel, by decide +kernel, p2, p3⟩, n1, n2, ⟨a1, a2, a5⟩, ⟨c1.rip, c1.arg3⟩, ⟨b1.1, b1.2.1⟩, b2, b3, b4 0 (by decide), b4 1 (by decide), b5, (b6 3 (by decide) (by decide)).trans p3⟩

/-- **The one run on `\.`, the writer with checks.** Before it the fourth argument cell and the cell behind a buffer of two hold a pattern. After n1 steps of `imgB` the machine is at `AH` with 2 in the answer cell; after 17 more it is at the writer's base and the fourth argument cell holds 2; after n2 more it is not stopped and at `retU`, with the status FAULT, and the cell behind the buffer holds its pattern. -/
theorem one_run_c_closed : (cpuA.mem.readN 0x2001000FFFF8 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuA.mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5) ∧
    ∃ n1 n2, ((X86.runP imgB n1 cpuA).stopped = false ∧ (X86.runP imgB n1 cpuA).rip = AH ∧ (X86.runP imgB n1 cpuA).mem.readN 0x200120000000 8 = 2) ∧
      ((X86.runP imgB (n1 + 17) cpuA).rip = 0x200000000000 ∧ (X86.runP imgB (n1 + 17) cpuA).mem.readN 0x2001000FFFF8 8 = 2) ∧
      ((X86.runP imgB (n1 + 17 + n2) cpuA).stopped = false ∧ (X86.runP imgB (n1 + 17 + n2) cpuA).rip = retU) ∧
      (X86.runP imgB (n1 + 17 + n2) cpuA).mem.readN 0x200130000000 8 = 1 ∧
      (X86.runP imgB (n1 + 17 + n2) cpuA).mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5 := by
  obtain ⟨n1, n2, ⟨a1, a2, a5⟩, c1, b1, b2, b3⟩ :=
    one_run_c S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) on_dot calledA
  rw [cnt_dot] at a5 c1 b3
  have p2 : cpuA.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 2)) 8 = 0xA5A5A5A5A5A5A5A5 := by decide +kernel
  exact ⟨⟨by decide +kernel, p2⟩, n1, n2, ⟨a1, a2, a5⟩, ⟨c1.rip, c1.arg3⟩, ⟨b1.1, b1.2.1⟩, b2, b3.trans p2⟩

end Brownfield.S2BOne

#print axioms Brownfield.S2BOne.retA_can
#print axioms Brownfield.S2BOne.runP_3
#print axioms Brownfield.S2BOne.callerMem_buf
#print axioms Brownfield.S2BOne.count_ran
#print axioms Brownfield.S2BOne.caller_ran
#print axioms Brownfield.S2BOne.writer_ran_u
#print axioms Brownfield.S2BOne.writer_ran_c
#print axioms Brownfield.S2BOne.one_run_u
#print axioms Brownfield.S2BOne.one_run_c
#print axioms Brownfield.S2BOne.calledA
#print axioms Brownfield.S2BOne.one_run_u_closed
#print axioms Brownfield.S2BOne.one_run_c_closed
