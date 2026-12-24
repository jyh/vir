/-
  Row 1113 (PREDICTIONS-SUDO-SHORT, SS2 to SS5; part 4 of PRICE-OVERFLOW.md): WHAT THE PACKED LOOP OF sudo 1.9.5p1 (CVE-2021-3156), COMPILED WITHOUT BOUNDS CHECKS, WRITES, FOR EVERY INPUT THAT HAS A TEXT (k not 0) AND EVERY SIZE OF `user_args` FROM ONE CELL ON: all of the text that the specification `p1Out` gives, from the buffer's start on, whether it fits or not. The twin of CaresShort.lean.
  - Part 0: `p1Out_le`: a text is no longer than the cells it was read from.
  - Part 1: `p1u_short`, in the source's stores: X86UpAny.lean's `p1_x86_any_out_reaches`, with a store whose buffer has Lq cells, enough for the text, and a call that says Ls.
  - Part 2: `p1u_ran`, in raw cells, at the addresses of s4/: RanUp.lean's `p1_ran` with the store's buffer as long as it has to be.
  - Part 3: `p1_overflow_pair`: one machine, a text that does not fit: without checks a normal return with the rest of the text in the caller's cells behind the buffer; with checks FAULT, and these cells as they were.
  - Part 4: closed calls: `\` NUL `a` NUL with one argument asked for, in TWO cells, what sudo's caller computes for the argument `\`.
  What it does NOT say: anything of an input for which one pass has no text (the loop reads behind `from` there; one closed call of that is `cve_2021_3156_pair`), of `from` lying behind `user_args` (`Called` has it in front, at 0x200200001000), of the whole of `set_cmnd`, from which the loop is cut out, or of cells that are not the caller's: the program's own stack is far away from the buffer here.
-/
import Brownfield.S2B.CaresShort

namespace Brownfield.SP1
open Brownfield.SU (isSp)

/-- A text is no longer than the cells it was read from. -/
theorem p1Out_le : ∀ (l : List Nat) (k : Nat) (S : List Nat), p1Out l k = some S → S.length ≤ l.length
  | l, 0, S, h => by
    rw [p1Out_zero] at h
    obtain rfl := Option.some.inj h
    exact Nat.zero_le _
  | [], k + 1, _, h => by simp [p1Out] at h
  | [b], k + 1, S, h => by
    simp only [p1Out] at h
    split at h
    · obtain rfl := Option.some.inj h
      simp
    · simp at h
  | b :: c :: r, k + 1, S, h => by
    by_cases h0 : b = 0
    · subst h0
      rw [p1Out_nul] at h
      obtain ⟨s, h', rfl⟩ := map_some h
      have i := p1Out_le (c :: r) k s h'
      simp only [List.length_cons] at i ⊢
      omega
    · by_cases h9 : b = 92
      · subst h9
        cases hs : isSp c with
        | true =>
          rw [p1Out_sp hs] at h
          obtain ⟨s, h', rfl⟩ := map_some h
          have i := p1Out_le (c :: r) (k + 1) s h'
          simp only [List.length_cons] at i ⊢
          omega
        | false =>
          rw [p1Out_esc hs] at h
          obtain ⟨s, h', rfl⟩ := map_some h
          have i := p1Out_le r (k + 1) s h'
          simp only [List.length_cons]
          omega
      · rw [p1Out_keep h0 h9] at h
        obtain ⟨s, h', rfl⟩ := map_some h
        have i := p1Out_le (c :: r) (k + 1) s h'
        simp only [List.length_cons] at i ⊢
        omega

end Brownfield.SP1

namespace Brownfield.S2BSudoS
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB Brownfield.S2BX
open Brownfield.SU (put vT bsR)
open Brownfield.SP1 (p1Out)
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua Called regF regF_at layFr layUa ffL fuS bsR_ffL wfR plR clR sepR lookFr lookUa callR cpu0)
open Brownfield.S2BRanC (aroundS wfA plA clA heldA apB held_union rep_of_held call_live p1c_ran)
open Brownfield.S2BRanE (around_cells)
open Brownfield.S2BRanS (heldS)
open Brownfield.S2BXC (Held frameR frameH)
open Brownfield.S2BXU (p1_halts_any p1_typed_any)
open Brownfield.LB (RelL relW_any okM_ok up_blind up_blind_main)
open Brownfield

/-! ## 1. In the source's stores -/

/-- **`p1u_short`.** The store's `user_args` has Lq cells, and the text fits them; the machine's call says that it has Ls, any number. The program without checks returns `user_args`, the text stands in the cells from the buffer's start with its last byte made a NUL, and `from` and every cell of the store around are as they were. -/
theorem p1u_short (ua fr size k : Int) (Lq Ls Lf : Nat) (fu ff : Int → Int) (S : List Nat)
    (hszR : inRange size = true) (hkR : inRange k = true)
    (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (hS : p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S) (hL : S.length ≤ Lq)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lq fu) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hfR : (σ ⊎ σf).R.lookup fr = some Lf) (huR : (σ ⊎ σf).R.lookup ua = some Lq)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γp (eTyUp size k) []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γp (eTyUp size k) []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Ls] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a)
    (hEnv : 8 * 50 ≤ Ly.env0.toNat - Ly.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ Ly.rsp0.toNat + 8 - Ly.stkLo.toNat) :
    ∃ mm, ∃ σ' ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γp (eTyUp size k) []).2 scaleLay σ' upTr (valOf vT) ws ∧
          (∀ i : Nat, i < Lq → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay ua) (BitVec.ofNat 64 i)) 8 =
            BitVec.ofInt 64 ((put ua (S.dropLast ++ [0]) fu) (ua + (i : Int)))) ∧
          (∀ i : Nat, i < Lf → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay fr) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (ff (fr + (i : Int)))) ∧
          Held σf (X86.runP p mm cpu).mem := by
  obtain ⟨a, w, σ', hs, hwv⟩ := p1_halts_any ua fr size k Lq Lf fu ff S hk hS hL σ σf hP hd hw
  obtain ⟨r, hsh, hr⟩ := okM_ok (up_blind_main size k)
  have hrel : RelL [.any, .len, .any, .len] [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Ls] [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lq] :=
    .cons (relW_any _) (.cons True.intro (.cons (relW_any _) (.cons True.intro .nil)))
  obtain ⟨mm, ws, ws', m', hR, hW, hv, -, hm', hRR⟩ := S3.B.G.compile_x86_short Γp [true, true] (eTyUp size k) upTr [.const (.cap fr), .const (.cap ua)] _ _
    (up_typedB size k) (up_wfB size k) (up_fnOk size k) (up_ok2 size k hszR hkR) (up_hlen fr ua) (up_good fr ua)
    (up_hT size k) (envRel_cap2 hfR huR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (up_srcInRange_typed size k fr ua Lf (σ ⊎ σf) hfR (by have := hpl fr Lf hfR; omega)) (up_blind size k) hrel hsh hr
    (RT.roomy_noRes (up_roomy size k) rfl hEnv hStk) a σ' w hs hwv
  obtain rfl := hW.eq rfl
  obtain ⟨hval, σq, hdq, hσ', hQ⟩ := p1_typed_any ua fr size k Lq Lf fu ff S hk hS hL σ σf hP hd hw a w σ' hs hwv
  rw [hval] at hv
  refine ⟨mm, σ', ws, m', hR, hv, fun i hi => ?_, fun i hi => ?_, fun q n hq i hi v hv' => ?_⟩
  · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) hQ hi
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell hR hm' hRR hlive hRq hi hHq
  · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) (sep_comm hQ) hi
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell hR hm' hRR hlive hRq hi hHq
  · have hRq := frameR hdq hq
    have hHq := frameH hdq hv'
    rw [← hσ'] at hRq hHq
    exact S3.B.G.readback_cell hR hm' hRR hlive hRq hi hHq

/-! ## 2. In raw cells -/

/-- **`p1u_ran`: THE PACKED LOOP OF sudo 1.9.5p1, COMPILED WITHOUT BOUNDS CHECKS AND CALLED AS s4/ CALLED IT, ON EVERY INPUT THAT HAS A TEXT, WITH A `user_args` OF ANY SIZE.** l is any list of bytes, `size` and k any numbers of the signed 64-bit range, k not 0; one pass over l has a text S for k arguments; the call says that `user_args` has Lu cells. The machine comes back to its caller with the status of a normal return and the answer 1, 0 (`user_args`, at offset 0), always.
All of S stands in the cells from the buffer's start on, with its last byte made a NUL: where it is longer than Lu, the bytes from the number Lu on stand BEHIND the buffer. These cells are as they were: M of them behind the end of both, the 512 in front of the buffer, and `from`. Of a cell that is none of these, nor the status, nor the answer, nothing is said: the program's own stack, environment and work cells are written, and the rest of the memory is not spoken of. S is what the VULNERABLE loop writes, the right text or not. -/
theorem p1u_ran {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (size k : Int) (hszR : inRange size = true) (hkR : inRange k = true) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (l : List Nat) (hb : ∀ b ∈ l, b < 256) (hl2 : l.length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    (S : List Nat) (hS : p1Out l (BitVec.ofInt 64 k).toNat = some S)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called l Lu ret0 s) :
    ∃ n, ((X86.runP (S2BRan.PR ilen size k) n s).stopped = false ∧ (X86.runP (S2BRan.PR ilen size k) n s).rip = ret0 ∧ (X86.runP (S2BRan.PR ilen size k) n s).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRan.PR ilen size k) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (S2BRan.PR ilen size k) n s).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (S2BRan.PR ilen size k) n s).mem.readN 0x200120000008 8 = 0 ∧
      (∀ i : Nat, i < S.length → (X86.runP (S2BRan.PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((S.dropLast ++ [0]).getD i 0)) ∧
      (∀ i : Nat, S.length ≤ i → i < max Lu S.length + M → (X86.runP (S2BRan.PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
      (∀ i : Nat, i < l.length → (X86.runP (S2BRan.PR ilen size k) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)) ∧
      ∀ i : Nat, i < 512 → (X86.runP (S2BRan.PR ilen size k) n s).mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 := by
  have hc := Brownfield.SP1.p1Out_count _ _ _ hS
  have hSp : 0 < S.length := by omega
  have hl : 0 < l.length := by
    have := List.count_le_length (a := 0) (l := l)
    omega
  have hN : S.length ≤ 2 ^ 20 := by
    have := Brownfield.SP1.p1Out_le _ _ _ hS
    omega
  obtain ⟨B, hBe, hNB, hLB, hB2⟩ : ∃ B, B = max Lu S.length ∧ S.length ≤ B ∧ Lu ≤ B ∧ B ≤ 2 ^ 20 :=
    ⟨_, rfl, Nat.le_max_right _ _, Nat.le_max_left _ _, Nat.max_le.2 ⟨hu2, hN⟩⟩
  rw [← hBe]
  have hB : 0 < B := by omega
  have w1 := wfR (s := s) hl hl2 hB hB2
  have w2 := wfA (Lu := B) (s := s) hM
  have ap := apB (l := l) (Lu := B) (M := M) (s := s) hl2
  have dj := disj_of_apart w1 w2 ap
  have hw := wf_union w1 w2 ap
  have hpl := placed_union (plR (s := s) hl hl2 hB hB2) (plA (Lu := B) (M := M) (s := s) hB2 hM2)
  have hcl := cells_union (clR (s := s) hl hl2 hB hB2 hb) (clA (Lu := B) (M := M) (s := s))
  have hH := held_union w1 dj w2 (heldS hl hl2 hB hB2 h.cells) (heldA (Lu := B) (M := M) (s := s) hM)
  have hlo : ∀ p n, (S2BRan.stR l B s ⊎ aroundS B M s).R.lookup p = some n → fr ≤ p := fun p n hp => by
    rcases lookupU hp with hp | hp
    · rcases S2BRan.inv hl hl2 hB hB2 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Int.le_refl _
      · unfold fr ua; omega
    · rcases lookupU hp with hp | hp
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
  have hbytes := S2BRan.bytesR_le ilen size k fun o => (hlen o).2
  have hfR := lookupR_left (σ₂ := aroundS B M s) (lookFr (s := s) hl hl2 hB hB2)
  have huR := lookupR_left (σ₂ := aroundS B M s) (lookUa (s := s) hl hl2 hB hB2)
  have hD : S3.DriverCall (S2BRan.layU (S2BRan.stubR ilen size k) ret0 (VIRBridge.Live (S2BRan.stR l B s ⊎ aroundS B M s) scaleLay)) [scaleLay fr, BitVec.ofNat 64 l.length, scaleLay ua, BitVec.ofNat 64 Lu]
      (scaleMem (S2BRan.stR l B s ⊎ aroundS B M s)) s := by
    have d := callR hl hl2 hu hu2 hb (S2BRan.stubR ilen size k) h
    exact call_live d (rep_of_held hw hpl hcl hH)
  obtain ⟨n, σ', ws, m', hR, hv, hua, hfr, hA⟩ := p1u_short ua fr size k B Lu l.length (fuS s) (ffL l) S hszR hkR hk (by rw [bsR_ffL l hb]; exact hS) hNB
    (S2BRan.stR l B s) (aroundS B M s) (sepR hl hl2 hB hB2) dj hw hpl hcl hfR huR
    (ilen := ilen) (base := base) (C := S2BRan.CR ilen size k) (p := S2BRan.PR ilen size k) (Ly := S2BRan.layU (S2BRan.stubR ilen size k) ret0 (VIRBridge.Live (S2BRan.stR l B s ⊎ aroundS B M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
    (Nat.lt_of_le_of_lt hbytes (by decide)) (Nat.le_of_ble_eq_true (S2BRan.need_main size k)) (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 (S2BRan.need_tbl size k) x hx))
    (S2BRan.layU_ok hw hpl hcl hlo) (S2BRan.hcanonR ilen size k fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h)
    (by show 8 * 50 ≤ env0.toNat - envLo.toNat; decide) (by show 16 * (1 + 2) + 8 ≤ rsp0.toNat + 8 - stkLo.toNat; decide)
  simp only [S3.R3] at hR
  obtain ⟨⟨r1, r2, r3, r4⟩, -, -, hW⟩ := hR
  have hv' : VIRC.B.VRel (lower2T Γp (eTyUp size k) []).2 scaleLay σ' (Ty.prod (Ty.base BTy.bool) (Ty.base BTy.int)) (Val.pair (Val.const (.bool true)) (Val.const (.int 0))) ws := hv
  have hws : ws = [1, 0] := by
    cases hv' with
    | pair h1 h2 => cases h1; cases h2; rfl
  subst hws
  rw [layUa] at hua
  rw [layFr] at hfr
  have hcA := around_cells hB2 hM hM2 hA
  have hdl : (S.dropLast ++ [0]).length = S.length := by rw [List.length_append, List.length_dropLast, List.length_singleton]; omega
  have hput : ∀ i : Nat, i < B → (X86.runP (S2BRan.PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 =
      BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((S.dropLast ++ [0]).length : Int) then (((S.dropLast ++ [0]).getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int)
        else (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt) := by
    intro i hi
    rw [hua i hi]
    first | done | rfl
  refine ⟨n, ⟨r1, r2, r3⟩, r4, hW 0 (by decide), hW 1 (by decide), fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_, hcA.1⟩
  · rw [hput i (by omega), if_pos ⟨by omega, by omega⟩, show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_natCast]
  · by_cases hi : i < B
    · rw [hput i hi, if_neg (by omega), show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]
    · have e := hcA.2 (i - B) (by omega)
      rw [show B + (i - B) = i by omega] at e
      exact e
  · rw [hfr i hi]
    show BitVec.ofInt 64 (((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int)) = _
    rw [show (fr + (i : Int) - fr).toNat = i by omega, BitVec.ofInt_natCast]

/-! ## 3. With and without checks, on one machine -/

/-- **`p1_overflow_pair`: THE OVERFLOW FOR EVERY TEXT THAT DOES NOT FIT, AND ITS CONTAINMENT BY CHECKS.** One machine s calls the packed loop of sudo 1.9.5p1 with a `user_args` of Lu cells, one at least, and one pass over `from` has a text S of more than Lu bytes. Compiled without checks the program comes back with the status of a normal return, and the bytes of S from the number Lu on, the last made a NUL, stand in the cells behind the buffer. Compiled with checks it comes back with the status FAULT, and these cells are as they were. "Comes back" is in both halves what it is in `p1u_ran`. -/
theorem p1_overflow_pair {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (size k : Int) (hszR : inRange size = true) (hkR : inRange k = true) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (l : List Nat) (hb : ∀ b ∈ l, b < 256) (hl2 : l.length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu)
    (S : List Nat) (hS : p1Out l (BitVec.ofInt 64 k).toNat = some S) (hlong : Lu < S.length)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called l Lu ret0 s) :
    (∃ n, ((X86.runP (S2BRan.PR ilen size k) n s).stopped = false ∧ (X86.runP (S2BRan.PR ilen size k) n s).rip = ret0 ∧ (X86.runP (S2BRan.PR ilen size k) n s).regs.get .rsp = 0x200110100000) ∧ (X86.runP (S2BRan.PR ilen size k) n s).mem.readN 0x200130000000 8 = 0 ∧
      ∀ i : Nat, Lu ≤ i → i < S.length → (X86.runP (S2BRan.PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((S.dropLast ++ [0]).getD i 0)) ∧
    ∃ n, ((X86.runP (S2BRanC.PR ilen size k) n s).stopped = false ∧ (X86.runP (S2BRanC.PR ilen size k) n s).rip = ret0 ∧ (X86.runP (S2BRanC.PR ilen size k) n s).regs.get .rsp = 0x200110100000) ∧ (X86.runP (S2BRanC.PR ilen size k) n s).mem.readN 0x200130000000 8 = 1 ∧
      ∀ i : Nat, Lu ≤ i → i < S.length → (X86.runP (S2BRanC.PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
  have hc := Brownfield.SP1.p1Out_count _ _ _ hS
  have hl : 0 < l.length := by
    have := List.count_le_length (a := 0) (l := l)
    omega
  have hN : S.length ≤ 2 ^ 20 := by
    have := Brownfield.SP1.p1Out_le _ _ _ hS
    omega
  constructor
  · obtain ⟨n, a1, a2, -, -, a3, -⟩ := p1u_ran hlen size k hszR hkR hk l hb hl2 Lu hu (by omega) 1 (by decide) (by decide) S hS hret h
    exact ⟨n, a1, a2, fun i _ hi => a3 i hi⟩
  · obtain ⟨n, b1, hor, -, -, hB⟩ := p1c_ran hlen size k hszR hkR hk l hl hb hl2 Lu hu (by omega) S.length (by omega) hN hret h
    rcases hor with ⟨S', hS', hfit, -⟩ | ⟨-, b2⟩
    · have e : S' = S := Option.some.inj (hS'.symm.trans hS)
      rw [e] at hfit
      exact absurd hfit (by omega)
    · refine ⟨n, b1, b2, fun i h1 h2 => ?_⟩
      have e := hB (i - Lu) (by omega)
      rw [show Lu + (i - Lu) = i by omega] at e
      exact e

/-! ## 4. Closed calls -/

/-- RanUp.lean's machine for `\` NUL `a` NUL with a `user_args` of TWO cells, what sudo's caller computes for the one argument `\` (its byte and its NUL), and with a pattern in the cell of the status, so that a normal return shows as a write. The cells of `user_args` and those behind it hold 0x77. With one argument asked for the text is NUL `a` and a space, three bytes. -/
def cpuT : X86.Cpu := { cpu0 with mem := (cpu0.mem.writeN 0x2001000FFFF8 2 8).writeN 0x200130000000 0xA5A5A5A5A5A5A5A5 8 }

theorem calledT : Called [92, 0, 97, 0] 2 0x500000 cpuT where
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
  arg2 := by decide +kernel
  arg3 := by decide +kernel
  cells := by decide +kernel

theorem textT : p1Out [92, 0, 97, 0] (BitVec.ofInt 64 1).toNat = some [0, 97, 32] := by decide

/-- **`\` NUL `a` NUL, one argument, in two cells, without checks:** the status cell and the cell behind the buffer held a pattern (the statement says these two; the buffer's two cells and the next one hold 0x77 by `cpuT`'s definition, which the statement does not say); the machine is back (not stopped, at the caller's address, the stack pointer above the return address: said so since row 1123, the non-author read of row 1113) with a normal return and the answer 1; the two cells of the buffer hold NUL and `a`, the ONE cell behind them a NUL, and the next its pattern. -/
theorem p1u_closed_short : (cpuT.mem.readN 0x200130000000 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuT.mem.readN 0x200300001010 8 = 0x77) ∧
    ∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).rip = 0x500000 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).regs.get .rsp = 0x200110100000) ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200120000000 8 = 1 ∧
      (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200300001000 8 = 0 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200300001008 8 = 97 ∧
      (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200300001010 8 = 0 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200300001018 8 = 0x77 := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  obtain ⟨n, h2, h4, h5, -, hc, hB, -, -⟩ := p1u_ran S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 2 (by decide) (by decide) 1 (by decide) (by decide) [0, 97, 32] textT (by decide) calledT
  exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), (hB 3 (by decide) (by decide)).trans (by decide +kernel)⟩

/-- **The same call with and without checks, on the one machine `cpuT`.** Without checks the machine is back with the status of a normal return and the cell behind the buffer holds a NUL; with checks it is back with the status FAULT and that cell holds its pattern. -/
theorem p1_closed_short_pair :
    (∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).rip = 0x500000 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200300001010 8 = 0) ∧
    ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).rip = 0x500000 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200130000000 8 = 1 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200300001010 8 = 0x77 := by
  obtain ⟨⟨n, a1, a2, a3⟩, m, b1, b2, b3⟩ := p1_overflow_pair S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 2 (by decide) [0, 97, 32] textT (by decide) (by decide) calledT
  exact ⟨⟨n, a1, a2, a3 2 (by decide) (by decide)⟩, m, b1, b2, (b3 2 (by decide) (by decide)).trans (by decide +kernel)⟩

end Brownfield.S2BSudoS

#print axioms Brownfield.SP1.p1Out_le
#print axioms Brownfield.S2BSudoS.p1u_short
#print axioms Brownfield.S2BSudoS.p1u_ran
#print axioms Brownfield.S2BSudoS.p1_overflow_pair
#print axioms Brownfield.S2BSudoS.p1u_closed_short
#print axioms Brownfield.S2BSudoS.p1_closed_short_pair
