/-
  row 1112 (PREDICTIONS-CARES-SHORT, SY2 to SY5): WHAT THE NAME WRITER OF c-ares 1.11.0 (CVE-2016-5180), COMPILED WITHOUT BOUNDS CHECKS, WRITES, FOR EVERY NAME AND EVERY SIZE OF BUFFER: all of the bytes that the specification `enc` gives, from the buffer's start on, whether they fit or not.
  - Part 1: `wvu_short`, in the source's stores: X86EvChk.lean's `wvc_done` for the program without checks, with a store whose buffer has Lq cells, enough for the bytes, and a call that says Ls.
  - Part 2: the bytes are at most two more than the name's. Part 3: `wvu_ran`, in raw cells, at the addresses of s4/: RanEvc.lean's `wvc_ran`, first end, with the store's buffer as long as it has to be.
  - Part 4: `wv_overflow_pair`: one machine, a name whose bytes do not fit: without checks a normal return with the rest of the bytes in the caller's cells behind the buffer; with checks FAULT, and these cells as they were.
  - Part 5: a closed call: `\.` in ONE cell, on a machine whose status cell and buffer hold a pattern.
  What it does NOT say: anything of a name that lies behind the buffer, where the bytes would fall on it (`Called` has the name in front, at 0x200200001000), of the whole of `ares_create_query`, from which this writer is cut out, or of cells that are not the caller's: the program's own stack is far away from the buffer here.
-/
import Brownfield.S2B.ShortCall
import Brownfield.S2B.LenSigs
import Brownfield.S2B.CaresHarm

namespace Brownfield.S2BRanS
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB Brownfield.S2BX
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR)
open Brownfield.CS (bv32 enc retC lab_len)
open Brownfield.CP (labsLt)
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua Called regF regF_at layFr layUa ffL fuS wfR plR clR sepR lookFr lookUa callR)
open Brownfield.S2BRanC (aroundS wfA plA clA heldA apB held_union held_region leftH mc mc_at rep_of_held call_live)
open Brownfield.S2BRanE (need_main need_tbl ffL_at bsR_name zero_at noZ_name labs_short retC_word around_cells encDot wvc_ran)
open Brownfield.S2BRanH (CRu PRu bytesU_le hcanonU stubU)
open Brownfield.S2BXE (Held frameR frameH)
open Brownfield.LB (RelL relW_any okM_ok ev_blind ev_blind_main)
open Brownfield

/-! ## 1. In the source's stores -/

/-- **`wvu_short`.** The store's buffer has Lq cells, and the bytes fit them; the machine's call says that it has Ls, any number. The program without checks returns the length or -1, all of the bytes stand in the cells from the buffer's start, and the name and every cell of the store around are as they were. -/
theorem wvu_short (q0 name z : Int) (Lq Ls Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hnR : (σ ⊎ σf).R.lookup name = some Ln) (hqR : (σ ⊎ σf).R.lookup q0 = some Lq)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γw eTyW []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Ls] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a)
    (hEnv : 8 * 46 ≤ Ly.env0.toNat - Ly.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ Ly.rsp0.toNat + 8 - Ly.stkLo.toNat) :
    ∃ mm, ∃ σ' ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γw eTyW []).2 scaleLay σ' wvTr (valOf (bv32 (retC (enc (bsR name fn z 0))))) ws ∧
          (∀ i : Nat, i < Lq → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay q0) (BitVec.ofNat 64 i)) 8 =
            BitVec.ofInt 64 ((put q0 (enc (bsR name fn z 0)).1 fq) (q0 + (i : Int)))) ∧
          (∀ i : Nat, i < Ln → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay name) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (fn (name + (i : Int)))) ∧
          Held σf (X86.runP p mm cpu).mem := by
  obtain ⟨a, w, σ', hs, hwv⟩ := wv_typed_halts_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL σ σf hP hd hw
  obtain ⟨r, hsh, hr⟩ := okM_ok ev_blind_main
  have hrel : RelL [.any, .len, .any, .len] [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Ls] [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] :=
    .cons (relW_any _) (.cons True.intro (.cons (relW_any _) (.cons True.intro .nil)))
  obtain ⟨mm, ws, ws', m', hR, hW, hv, -, hm', hRR⟩ := S3.B.G.compile_x86_short Γw [true, true] eTyW wvTr [.const (.cap name), .const (.cap q0)] _ _
    wv_typedB wv_wfB wv_fnOk wv_ok2 (wv_hlen name q0) (wv_good name q0)
    wv_hT (envRel_cap2 hnR hqR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (wv_srcInRange_typed name q0 Ln (σ ⊎ σf) hnR (by have := hpl name Ln hnR; omega)) ev_blind hrel hsh hr
    (RT.roomy_noRes ev_roomy rfl hEnv hStk) a σ' w hs hwv
  obtain rfl := hW.eq rfl
  obtain ⟨hval, σq, hdq, hσ', hQ⟩ := wv_value_typed_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL σ σf hP hd hw a w σ' hs hwv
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

/-! ## 2. How many bytes -/

theorem encW_le : ∀ (n : Nat) (s : List Nat), s.length ≤ n → (Brownfield.CS.encW s).1.length ≤ s.length + 2
  | _, [], _ => by simp [Brownfield.CS.encW]
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, b :: r, h => by
    have hl := lab_len (b :: r)
    rw [Brownfield.CS.encW]
    by_cases h46 : b = 46
    · rw [if_pos h46]
      exact Nat.zero_le _
    · rw [if_neg h46]
      by_cases h63 : 63 < (Brownfield.CS.lab (b :: r)).1.length
      · rw [if_pos h63]
        exact Nat.zero_le _
      · rw [if_neg h63]
        have ih := encW_le n ((Brownfield.CS.lab (b :: r)).2.drop 1) (by rw [List.length_drop]; rw [List.length_cons] at h hl; omega)
        rw [List.length_drop] at ih
        show ((Brownfield.CS.lab (b :: r)).1.length :: ((Brownfield.CS.lab (b :: r)).1 ++ (Brownfield.CS.encW ((Brownfield.CS.lab (b :: r)).2.drop 1)).1)).length ≤ _
        rw [List.length_cons, List.length_append]
        by_cases h0 : (Brownfield.CS.lab (b :: r)).2 = []
        · have e : (Brownfield.CS.encW ((Brownfield.CS.lab (b :: r)).2.drop 1)).1.length = 1 := by
            rw [h0]
            simp [Brownfield.CS.encW]
          omega
        · have hp := List.length_pos_iff.2 h0
          omega

/-- The writer's bytes are at most two more than the name's. -/
theorem enc_le2 (s : List Nat) : (enc s).1.length ≤ s.length + 2 := by
  by_cases h : s = [46]
  · rw [enc, if_pos h]
    exact Nat.le_trans (encW_le 0 [] (Nat.le_refl _)) (Nat.add_le_add_right (Nat.zero_le _) 2)
  · rw [enc, if_neg h]
    exact encW_le s.length s (Nat.le_refl _)

/-! ## 3. In raw cells -/

/-- RanUc.lean's `heldR`, from the name's cells alone: the call says nothing true of the longer buffer. -/
theorem heldS {l : List Nat} {B : Nat} {s : X86.Cpu} (hl : 0 < l.length) (hl2 : l.length ≤ 2 ^ 20) (hu : 0 < B) (hu2 : B ≤ 2 ^ 20)
    (hc : ∀ i : Nat, i < l.length → s.mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)) : S2BXC.Held (S2BRan.stR l B s) s.mem :=
  held_union (wf_region hl (regF_at _ _ _)) (disj_of_apart (wf_region hl (regF_at _ _ _)) (wf_region hu (regF_at _ _ _)) (S2BRan.apR hl hl2 hu hu2)) (wf_region hu (regF_at _ _ _))
    (held_region (regF_at _ _ _) fun i hi => by
      rw [layFr, hc i hi, ffL_at, BitVec.ofInt_natCast])
    (held_region (regF_at _ _ _) fun i _ => by
      rw [layUa]
      show _ = BitVec.ofInt 64 ((s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt)
      rw [show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt])

/-- **`wvu_ran`: THE NAME WRITER OF c-ares 1.11.0, COMPILED WITHOUT BOUNDS CHECKS AND CALLED AS s4/ CALLED IT, ON EVERY NAME, WITH A BUFFER OF ANY SIZE.** nm is any list of bytes without a NUL, r any bytes behind its NUL; the call says that the buffer has Lu cells. The machine comes back to its caller with the status of a normal return, always, and the answer is the number of the bytes, or 4294967295 where the name is refused.
All of the bytes that the specification `enc` gives stand in the cells from the buffer's start on: where they are more than Lu, those from the byte number Lu on stand BEHIND the buffer. These cells are as they were: M of them behind the end of both, the 512 in front of the buffer, and the name. Of a cell that is none of these, nor the status, nor the answer, nothing is said: the program's own stack, environment and work cells are written, and the rest of the memory is not spoken of (row 1114). -/
theorem wvu_ran {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length < 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called (nm ++ 0 :: r) Lu ret0 s) :
    ∃ n, ((X86.runP (PRu ilen) n s).stopped = false ∧ (X86.runP (PRu ilen) n s).rip = ret0 ∧ (X86.runP (PRu ilen) n s).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (PRu ilen) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (PRu ilen) n s).mem.readN 0x200120000000 8 = (if (enc nm).2 = true then BitVec.ofNat 64 (enc nm).1.length else 0xFFFFFFFF) ∧
      (∀ i : Nat, i < (enc nm).1.length → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
      (∀ i : Nat, (enc nm).1.length ≤ i → i < max Lu (enc nm).1.length + M → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
      (∀ i : Nat, i < (nm ++ 0 :: r).length → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((nm ++ 0 :: r).getD i 0)) ∧
      ∀ i : Nat, i < 512 → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 := by
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hl : 0 < (nm ++ 0 :: r).length := by omega
  have hl2' : (nm ++ 0 :: r).length ≤ 2 ^ 20 := Nat.le_of_lt hl2
  have hb : ∀ b ∈ nm ++ 0 :: r, b < 256 := by
    intro b hb
    rcases List.mem_append.1 hb with h1 | h1
    · exact (h0 b h1).2
    · rcases List.mem_cons.1 h1 with e | h1
      · rw [e]; decide
      · exact hr b h1
  have hbs := bsR_name nm (0 :: r) fun b hb => (h0 b hb).2
  have hN : (enc nm).1.length ≤ 2 ^ 20 := by have := enc_le2 nm; omega
  obtain ⟨B, hBe, hNB, hLB, hB2⟩ : ∃ B, B = max Lu (enc nm).1.length ∧ (enc nm).1.length ≤ B ∧ Lu ≤ B ∧ B ≤ 2 ^ 20 :=
    ⟨_, rfl, Nat.le_max_right _ _, Nat.le_max_left _ _, Nat.max_le.2 ⟨hu2, hN⟩⟩
  rw [← hBe]
  have hB : 0 < B := by omega
  have w1 := wfR (s := s) hl hl2' hB hB2
  have w2 := wfA (Lu := B) (s := s) hM
  have ap := apB (l := nm ++ 0 :: r) (Lu := B) (M := M) (s := s) hl2'
  have dj := disj_of_apart w1 w2 ap
  have hw := wf_union w1 w2 ap
  have hpl := placed_union (plR (s := s) hl hl2' hB hB2) (plA (Lu := B) (M := M) (s := s) hB2 hM2)
  have hcl := cells_union (clR (s := s) hl hl2' hB hB2 hb) (clA (Lu := B) (M := M) (s := s))
  have hH := held_union w1 dj w2 (heldS hl hl2' hB hB2 h.cells) (heldA (Lu := B) (M := M) (s := s) hM)
  have hlo : ∀ p n, (S2BRan.stR (nm ++ 0 :: r) B s ⊎ aroundS B M s).R.lookup p = some n → fr ≤ p := fun p n hp => by
    rcases lookupU hp with hp | hp
    · rcases S2BRan.inv hl hl2' hB hB2 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Int.le_refl _
      · unfold fr ua; omega
    · rcases lookupU hp with hp | hp
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
  have hbytes := bytesU_le ilen fun o => (hlen o).2
  have hfR := lookupR_left (σ₂ := aroundS B M s) (lookFr (s := s) hl hl2' hB hB2)
  have huR := lookupR_left (σ₂ := aroundS B M s) (lookUa (s := s) hl hl2' hB hB2)
  have hD : S3.DriverCall (S2BRan.layU (stubU ilen) ret0 (VIRBridge.Live (S2BRan.stR (nm ++ 0 :: r) B s ⊎ aroundS B M s) scaleLay)) [scaleLay fr, BitVec.ofNat 64 (nm ++ 0 :: r).length, scaleLay ua, BitVec.ofNat 64 Lu]
      (scaleMem (S2BRan.stR (nm ++ 0 :: r) B s ⊎ aroundS B M s)) s := by
    have d := callR hl hl2' hu hu2 hb (stubU ilen) h
    exact call_live d (rep_of_held hw hpl hcl hH)
  have hnm := Nat.le_of_ble_eq_true need_main
  have hnt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ 2048 := fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 need_tbl x hx)
  have hE : 8 * 46 ≤ env0.toNat - envLo.toNat := by decide
  have hT : 16 * (1 + 2) + 8 ≤ rsp0.toNat + 8 - stkLo.toNat := by decide
  have hzL : (nm.length : Int) < ((nm ++ 0 :: r).length : Int) := by omega
  have hlab : labsLt (2 ^ 31) (bsR fr (ffL (nm ++ 0 :: r)) (nm.length : Int) 0) := by
    rw [hbs]
    exact labs_short (2 ^ 31) nm.length nm (Nat.le_refl _) (by omega)
  obtain ⟨n, σ', ws, m', hR, hv, hua, hfr, hA⟩ := wvu_short ua fr (nm.length : Int) B Lu (nm ++ 0 :: r).length (fuS s) (ffL (nm ++ 0 :: r)) (by omega) hzL (zero_at nm r) (noZ_name nm r h0) hlab
    (by rw [hbs]; omega) (S2BRan.stR (nm ++ 0 :: r) B s) (aroundS B M s) (sepR hl hl2' hB hB2) dj hw hpl hcl hfR huR
    (ilen := ilen) (base := base) (C := CRu ilen) (p := PRu ilen) (Ly := S2BRan.layU (stubU ilen) ret0 (VIRBridge.Live (S2BRan.stR (nm ++ 0 :: r) B s ⊎ aroundS B M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
    (Nat.lt_of_le_of_lt hbytes (by decide)) hnm hnt (S2BRan.layU_ok hw hpl hcl hlo) (hcanonU ilen fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h) hE hT
  rw [hbs] at hv
  simp only [S3.R3] at hR
  obtain ⟨⟨r1, r2, r3, r4⟩, -, -, hW⟩ := hR
  have hv' : VIRC.B.VRel (lower2T Γw eTyW []).2 scaleLay σ' (Ty.base (BTy.bits .w32)) (Val.const (.bits .w32 (retC (enc nm)))) ws := hv
  have hws : ws = [(retC (enc nm)).setWidth 64] := by
    cases hv' with
    | bits => rfl
  subst hws
  rw [layUa] at hua
  rw [layFr] at hfr
  have hc := around_cells hB2 hM hM2 hA
  have hput : ∀ i : Nat, i < B → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 =
      BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((enc nm).1.length : Int) then (((enc nm).1.getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int)
        else (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt) := by
    intro i hi
    rw [hua i hi, hbs]
    first | done | rfl
  refine ⟨n, ⟨r1, r2, r3⟩, r4, ?_, fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_, hc.1⟩
  · exact Eq.trans (hW 0 (show 0 < 1 by decide)) (retC_word (enc nm) (by omega))
  · rw [hput i (by omega), if_pos ⟨by omega, by omega⟩, show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_natCast]
  · by_cases hi : i < B
    · rw [hput i hi, if_neg (by omega), show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]
    · have e := hc.2 (i - B) (by omega)
      rw [show B + (i - B) = i by omega] at e
      exact e
  · rw [hfr i hi, ffL_at, BitVec.ofInt_natCast]

/-! ## 4. With and without checks, on one machine -/

/-- **`wv_overflow_pair`: THE OVERFLOW FOR EVERY NAME WHOSE BYTES DO NOT FIT, AND ITS CONTAINMENT BY CHECKS.** One machine s calls the name writer of c-ares 1.11.0 with a buffer of Lu cells, and the specification gives more than Lu bytes for the name. Compiled without checks the program comes back with the status of a normal return, and the bytes from the number Lu on stand in the cells behind the buffer.
Compiled with checks it comes back with the status FAULT, and these cells are as they were. "Comes back" is in both halves what it is in `wvu_ran`: not stopped, at the caller's address, and the stack pointer above the return address, which the start does not have (row 1114: `rip = ret0` alone holds at the start too where ret0 is the program's own entry). -/
theorem wv_overflow_pair {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length < 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hlong : Lu < (enc nm).1.length)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called (nm ++ 0 :: r) Lu ret0 s) :
    (∃ n, ((X86.runP (PRu ilen) n s).stopped = false ∧ (X86.runP (PRu ilen) n s).rip = ret0 ∧ (X86.runP (PRu ilen) n s).regs.get .rsp = 0x200110100000) ∧ (X86.runP (PRu ilen) n s).mem.readN 0x200130000000 8 = 0 ∧
      ∀ i : Nat, Lu ≤ i → i < (enc nm).1.length → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
    ∃ n, ((X86.runP (S2BRanE.PR ilen) n s).stopped = false ∧ (X86.runP (S2BRanE.PR ilen) n s).rip = ret0 ∧ (X86.runP (S2BRanE.PR ilen) n s).regs.get .rsp = 0x200110100000) ∧ (X86.runP (S2BRanE.PR ilen) n s).mem.readN 0x200130000000 8 = 1 ∧
      ∀ i : Nat, Lu ≤ i → i < (enc nm).1.length → (X86.runP (S2BRanE.PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hN : (enc nm).1.length ≤ 2 ^ 20 := by have := enc_le2 nm; omega
  constructor
  · obtain ⟨n, a1, a2, -, a3, -⟩ := wvu_ran hlen nm r h0 hr hl2 Lu hu (by omega) 1 (by decide) (by decide) hret h
    exact ⟨n, a1, a2, fun i _ hi => a3 i hi⟩
  · obtain ⟨n, b1, hor, -, hB⟩ := wvc_ran hlen nm r h0 hr (Nat.le_of_lt hl2) Lu hu (by omega) (enc nm).1.length (by omega) hN hret h
    rcases hor with ⟨hc, -⟩ | ⟨-, b2⟩
    · exact absurd hc (by omega)
    · refine ⟨n, b1, b2, fun i h1 h2 => ?_⟩
      have e := hB (i - Lu) (by omega)
      rw [show Lu + (i - Lu) = i by omega] at e
      exact e

/-! ## 5. A closed call -/

/-- RanEvc.lean's machine for `\.` with a buffer of ONE cell, and with a pattern in the cell of the status, so that a normal return shows as a write. The bytes of `\.` are 1, 46, 0. -/
def cpuE : X86.Cpu := { S2BRanE.cpuD 1 with mem := (S2BRanE.cpuD 1).mem.writeN 0x200130000000 0xA5A5A5A5A5A5A5A5 8 }

theorem calledE : Called ([92, 46] ++ 0 :: []) 1 0x500000 cpuE where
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

/-- **`\.` in one cell, without checks:** the status cell and the cells behind the buffer held a pattern; the machine is back with a normal return and the answer 3; the one cell of the buffer holds 1, the two cells BEHIND it 46 and 0, and the third its pattern. -/
theorem wvu_closed_short : (cpuE.mem.readN 0x200130000000 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuE.mem.readN 0x200300001008 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuE.mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5) ∧
    ∃ n, (X86.runP (PRu S2BRan.S4.ilen) n cpuE).rip = 0x500000 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200120000000 8 = 3 ∧
      (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200300001000 8 = 1 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200300001008 8 = 46 ∧
      (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200300001010 8 = 0 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200300001018 8 = 0xA5A5A5A5A5A5A5A5 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  obtain ⟨n, ⟨-, h2, -⟩, h4, h5, hc, hB, -, -⟩ := wvu_ran S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) 1 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledE
  rw [encDot] at h5 hc hB
  exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), (hB 3 (by decide) (by decide)).trans (by decide +kernel)⟩

/-- **`\.` in one cell, with and without checks, on the one machine `cpuE`** (row 1114: a closed call of `wv_overflow_pair`, which had none). Without checks the machine is back with the status of a normal return and the two cells behind the buffer hold 46 and 0; with checks it is back with the status FAULT and the two cells hold their pattern. -/
theorem wv_closed_pair :
    (∃ n, ((X86.runP (PRu S2BRan.S4.ilen) n cpuE).stopped = false ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).rip = 0x500000 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200300001008 8 = 46 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuE).mem.readN 0x200300001010 8 = 0) ∧
    ∃ n, ((X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuE).stopped = false ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuE).rip = 0x500000 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuE).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuE).mem.readN 0x200130000000 8 = 1 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuE).mem.readN 0x200300001008 8 = 0xA5A5A5A5A5A5A5A5 ∧
      (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuE).mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5 := by
  have hl : 1 < (enc [92, 46]).1.length := by rw [encDot]; decide
  obtain ⟨⟨n, a1, a2, a3⟩, m, b1, b2, b3⟩ := wv_overflow_pair S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) 1 (by decide) hl (by decide) calledE
  rw [encDot] at a3 b3
  exact ⟨⟨n, a1, a2, a3 1 (by decide) (by decide), a3 2 (by decide) (by decide)⟩, m, b1, b2, (b3 1 (by decide) (by decide)).trans (by decide +kernel), (b3 2 (by decide) (by decide)).trans (by decide +kernel)⟩

end Brownfield.S2BRanS

#print axioms Brownfield.S2BRanS.wvu_short
#print axioms Brownfield.S2BRanS.enc_le2
#print axioms Brownfield.S2BRanS.wvu_ran
#print axioms Brownfield.S2BRanS.wv_overflow_pair
#print axioms Brownfield.S2BRanS.wvu_closed_short
#print axioms Brownfield.S2BRanS.wv_closed_pair
