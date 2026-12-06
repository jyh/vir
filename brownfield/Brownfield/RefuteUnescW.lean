/-
  STATUS-vir row 822 (PREDICTIONS-UNESC-W-R; PRICE-UNESC-W-0B step R): sudo 1.9.5p1's set_cmnd W twin (CVE-2021-3156) REFUTED
  in the term, by RefuteUnescD6's route over the HARDENED cap-var term (T at the c-ares whole's hardened intake + `--in-tag 2
  --ret-heap`: UnescWWjProbe's `e_vu`). Its closed instance substitutes Γ₀ = [CAP_s2, CAP_s1, CAP_call, CAP_NewArgv] (index 0
  first), each in turn, by the witness store's caps, as `eUpj'` does for D6's two. One concrete FOUR-region store meets the
  precondition and the term's S1 run from it STICKS (kernel evaluation, fuel 4000); by `refute_of_stuck_e` no triple holds,
  whatever the postcondition. The store is built from the empty store by L2's own operations: per region, an alloc at the base
  `Store.nextBase` gives, then its cells written by `store`; the precondition and well-formedness are DERIVED from `alloc_axiom`,
  `store_at` and `op_frame` (RefuteUnesc's `wst`/`pre_of`, generalised to a region at any base and to four regions). The bytes
  are generated (UnescWWit.lean, from object-SUDO/w_cases.txt). Each run is one TRUE kernel fact about a small `verdict`
  (stuck, done, the stuck load's cell), so a red changes only the small half (card big-decide-split). Controls: the fixed
  release's term finishes from all three stores, and the unfixed release's term finishes from the no-backslash store W3.
  The heap region `call` is heapcap's TRUSTED allocator contract: the caller provides a fresh region of the size asked.
  DECLARED: under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, so the
  program refuted is not byte-for-byte sudo's caller.
-/
import Brownfield.NeedsDomainJ
import Brownfield.UnescWWjProbe
import Brownfield.UnescWWit

namespace Brownfield.SRW
open VIRC VIRL1 VIRL2
open Brownfield.SR (nxt op_run idx regionAt_congr sep_congr_left doneB)
open Brownfield.NDJ (refute_of_stuck_e)
open Brownfield.UWJ (e_vu e_fx)

/-! ## A region at any base: alloc, then its cells written in order -/

/-- Each (i, v) written into the region at cap p, in order (RefuteUnesc's `wr`, at cap p). -/
def wrP (p : Int) : List (Int × Int) → Store → Store
  | [], σ => σ
  | (i, v) :: ws, σ => wrP p ws (nxt .store [.const (.cap p), .const (.int i), .const (.int v)] σ)

/-- The region's contents after those writes, as `store_at` states them. -/
def updP (p : Int) (f : Int → Int) : List (Int × Int) → Int → Int
  | [] => f
  | (i, v) :: ws => updP p (Function.update f (p + i) v) ws

theorem wrP_spec (p : Int) (L : Nat) (R : Assn) : ∀ (ws : List (Int × Int)) (f : Int → Int) (σ : Store),
    (∀ iv ∈ ws, 0 ≤ iv.1 ∧ iv.1 < (L : Int)) → (RegionAt p L f ∗ R) σ → Store.WF σ →
    (RegionAt p L (updP p f ws) ∗ R) (wrP p ws σ) ∧ Store.WF (wrP p ws σ)
  | [], _, _, _, h, hwf => ⟨h, hwf⟩
  | (i, v) :: ws, f, σ, hb, h, hwf => by
    obtain ⟨c, -, hQ, hwf'⟩ := op_run (op_frame R (store_at p L f i v (hb (i, v) (by simp)))) h hwf
    exact wrP_spec p L R ws _ _ (fun iv hm => hb iv (by simp [hm])) (sep_pure_left hQ).2 hwf'

/-- Cell a of the region at p holds bs[a - p] (only p ≤ a < p + |bs| is ever read: `RegionAt` sees its region only). -/
def byteAt (p : Int) (bs : List Int) (a : Int) : Int := bs.getD (a - p).toNat 0

/-- The writes leave exactly the bytes, from a finite check over the region's indices (by `decide` per witness). -/
theorem agreeP (p : Int) (bs : List Int)
    (hc : ∀ i < bs.length, updP p (fun _ => 0) (idx 0 bs) (p + i) = byteAt p bs (p + i)) :
    ∀ a, Store.InRegion a p bs.length → updP p (fun _ => 0) (idx 0 bs) a = byteAt p bs a := by
  intro a ⟨h0, h1⟩
  have h := hc (a - p).toNat (by omega)
  have e : p + ((a - p).toNat : Int) = a := by omega
  rwa [e] at h

/-- `alloc n` (n > 0) returns the cap at `Store.nextBase σ`, read off `opStep`. -/
theorem alloc_base (n : Int) (hn : 0 < n) (σ : Store) :
    (opStep .alloc [.const (.int n)] σ).map Prod.fst = some (.const (.cap (Store.nextBase σ))) := by
  simp [opStep, Store.alloc, hn]

/-- One region: alloc |bs|, then bs written into it in order. -/
def regB (bs : List Int) (p : Int) (σ : Store) : Store :=
  wrP p (idx 0 bs) (nxt .alloc [.const (.int bs.length)] σ)

/-- The region built by `regB`, framed by whatever R held before; its base p is `Store.nextBase σ` (hp, never assumed). -/
theorem regB_spec (bs : List Int) (p : Int) (R : Assn) (σ : Store) (hL : 0 < bs.length) (hp : Store.nextBase σ = p)
    (hb : ∀ iv ∈ idx 0 bs, 0 ≤ iv.1 ∧ iv.1 < (bs.length : Int))
    (hc : ∀ i < bs.length, updP p (fun _ => 0) (idx 0 bs) (p + i) = byteAt p bs (p + i))
    (hR : R σ) (hwf : Store.WF σ) :
    (RegionAt p bs.length (byteAt p bs) ∗ R) (regB bs p σ) ∧ Store.WF (regB bs p σ) := by
  obtain ⟨v, hop, hQ, hwf'⟩ := op_run (op_frame R (alloc_axiom (bs.length : Int) (by omega))) (emp_sep hR) hwf
  obtain ⟨q, hv, hr⟩ := sep_ex_pure_left hQ
  have hpb := alloc_base (bs.length : Int) (by omega) σ
  rw [hop, hp] at hpb
  have hq : q = p := by
    have e : v = .const (.cap p) := by simpa using hpb
    rw [e] at hv
    cases hv
    rfl
  rw [hq] at hr
  have hr' : (RegionAt p bs.length (fun _ => 0) ∗ R) (nxt .alloc [.const (.int bs.length)] σ) := hr
  obtain ⟨h, hw⟩ := wrP_spec p bs.length R (idx 0 bs) _ _ hb hr' hwf'
  exact ⟨sep_congr_left (fun _ => regionAt_congr (agreeP p bs hc)) h, hw⟩

/-! ## The four-region witness store and its precondition -/

/-- The witness store: NewArgv's tags at pN, s1 at p1, s2 at p2, then the heap region call at pC, each allocated then
  written, in that order. -/
def wst4 (tags s1 s2 heap : List Int) (pN p1 p2 pC : Int) : Store :=
  regB heap pC (regB s2 p2 (regB s1 p1 (regB tags pN Store.empty)))

/-- The precondition: the four regions holding exactly the witness's cells (outermost the last allocated). -/
def P4 (tags s1 s2 heap : List Int) (pN p1 p2 pC : Int) : Assn :=
  RegionAt pC heap.length (byteAt pC heap) ∗ (RegionAt p2 s2.length (byteAt p2 s2) ∗
    (RegionAt p1 s1.length (byteAt p1 s1) ∗ RegionAt pN tags.length (byteAt pN tags)))

/-- The precondition at `wst4`, from L2's op triples; each base is `Store.nextBase` of the store before it (hpN … hpC). -/
theorem pre4 (tags s1 s2 heap : List Int) (pN p1 p2 pC : Int)
    (hLN : 0 < tags.length) (hL1 : 0 < s1.length) (hL2 : 0 < s2.length) (hLC : 0 < heap.length)
    (hpN : Store.nextBase Store.empty = pN)
    (hp1 : Store.nextBase (regB tags pN Store.empty) = p1)
    (hp2 : Store.nextBase (regB s1 p1 (regB tags pN Store.empty)) = p2)
    (hpC : Store.nextBase (regB s2 p2 (regB s1 p1 (regB tags pN Store.empty))) = pC)
    (hbN : ∀ iv ∈ idx 0 tags, 0 ≤ iv.1 ∧ iv.1 < (tags.length : Int))
    (hb1 : ∀ iv ∈ idx 0 s1, 0 ≤ iv.1 ∧ iv.1 < (s1.length : Int))
    (hb2 : ∀ iv ∈ idx 0 s2, 0 ≤ iv.1 ∧ iv.1 < (s2.length : Int))
    (hbC : ∀ iv ∈ idx 0 heap, 0 ≤ iv.1 ∧ iv.1 < (heap.length : Int))
    (hcN : ∀ i < tags.length, updP pN (fun _ => 0) (idx 0 tags) (pN + i) = byteAt pN tags (pN + i))
    (hc1 : ∀ i < s1.length, updP p1 (fun _ => 0) (idx 0 s1) (p1 + i) = byteAt p1 s1 (p1 + i))
    (hc2 : ∀ i < s2.length, updP p2 (fun _ => 0) (idx 0 s2) (p2 + i) = byteAt p2 s2 (p2 + i))
    (hcC : ∀ i < heap.length, updP pC (fun _ => 0) (idx 0 heap) (pC + i) = byteAt pC heap (pC + i)) :
    P4 tags s1 s2 heap pN p1 p2 pC (wst4 tags s1 s2 heap pN p1 p2 pC) ∧
      Store.WF (wst4 tags s1 s2 heap pN p1 p2 pC) := by
  unfold P4 wst4
  obtain ⟨hN, wN⟩ := regB_spec tags pN Assn.emp Store.empty hLN hpN hbN hcN rfl wf_empty
  obtain ⟨h1, w1⟩ := regB_spec s1 p1 _ _ hL1 hp1 hb1 hc1 (sep_emp_inv (sep_comm hN)) wN
  obtain ⟨h2, w2⟩ := regB_spec s2 p2 _ _ hL2 hp2 hb2 hc2 h1 w1
  exact regB_spec heap pC _ _ hLC hpC hbC hcC h2 w2

theorem preW1 : P4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1 (wst4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1) ∧
    Store.WF (wst4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1) :=
  pre4 _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem preW2 : P4 tagsW2 s1W2 s2W2 heapW2 bNW2 b1W2 b2W2 bCW2 (wst4 tagsW2 s1W2 s2W2 heapW2 bNW2 b1W2 b2W2 bCW2) ∧
    Store.WF (wst4 tagsW2 s1W2 s2W2 heapW2 bNW2 b1W2 b2W2 bCW2) :=
  pre4 _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## The closed instance and its S1 runs -/

/-- The CLOSED instance of a W term: Γ₀ = [CAP_s2, CAP_s1, CAP_call, CAP_NewArgv] (index 0 first), each substituted in turn by
  its region's cap (s2 by p2, s1 by p1, call by pC, NewArgv by pN), as `eUpj'` does for D6's two. -/
def eW (t : Tm₂) (pN p1 p2 pC : Int) : Tm₂ :=
  (((t.subst 0 (.const (.cap p2) : Atom₂)).subst 0 (.const (.cap p1) : Atom₂)).subst 0 (.const (.cap pC) : Atom₂)).subst 0
    (.const (.cap pN) : Atom₂)

theorem frag_vuW1 : Fragment.ok (eW e_vu bNW1 b1W1 b2W1 bCW1) = true := by decide +kernel
theorem frag_vuW2 : Fragment.ok (eW e_vu bNW2 b1W2 b2W2 bCW2) = true := by decide +kernel

/-- The operands of the state's `load`, if the state is a `load` whose operands evaluate to (cap q, int j). -/
def loadAt (s : St × Store) : Option (Int × Int) :=
  match s.1 with
  | .run (.letOp .load os _) ρ _ =>
      match Opd.evalL ρ os with
      | some [.const (.cap q), .const (.int j)] => some (q, j)
      | _ => none
  | _ => none

/-- A run's verdict in small form: stuck (S1's fault, not `done`), done, and the cell of the state's load. -/
def verdict (s : St × Store) : Bool × Bool × Option (Int × Int) := (stuckB s, doneB s, loadAt s)

theorem stuckB_of_verdict {s : St × Store} {b : Bool} {c : Option (Int × Int)} (h : verdict s = (true, b, c)) :
    stuckB s = true := by
  unfold verdict at h
  exact (Prod.mk.inj h).1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- RW1: 1.9.5p1 on W1 (s1 = "a\", NewArgv = tags 0,1,0, heap 3): STUCK at the load of s1[3], one past s1's NUL: the walk past
  the trailing backslash that CVE-2021-3156 is (T: step 502, the same cell). -/
theorem vuW1_v : verdict (runIR 4000 (.run (lowerT (eW e_vu bNW1 b1W1 b2W1 bCW1)) [] [],
    wst4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1)) = (true, false, some (b1W1, 3)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- RW2: 1.9.5p1 on W2 (s1 = "\", s2 = "xyz", tags 0,1,2,0, heap 6): STUCK at the load of s1[2], one past s1's NUL (T: step 513). -/
theorem vuW2_v : verdict (runIR 4000 (.run (lowerT (eW e_vu bNW2 b1W2 b2W2 bCW2)) [] [],
    wst4 tagsW2 s1W2 s2W2 heapW2 bNW2 b1W2 b2W2 bCW2)) = (true, false, some (b1W2, 2)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- RW3 (control): 1.9.5p1 FINISHES on W3, the store with no backslash (T: done at step 1125). -/
theorem vuW3_v : verdict (runIR 4000 (.run (lowerT (eW e_vu bNW3 b1W3 b2W3 bCW3)) [] [],
    wst4 tagsW3 s1W3 s2W3 heapW3 bNW3 b1W3 b2W3 bCW3)) = (false, true, none) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- RW3 (control): 1.9.5p2, the fix, FINISHES on W1 (T: done at step 688). -/
theorem fxW1_v : verdict (runIR 4000 (.run (lowerT (eW e_fx bNW1 b1W1 b2W1 bCW1)) [] [],
    wst4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1)) = (false, true, none) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- RW3 (control): 1.9.5p2 FINISHES on W2 (T: done at step 1229). -/
theorem fxW2_v : verdict (runIR 4000 (.run (lowerT (eW e_fx bNW2 b1W2 b2W2 bCW2)) [] [],
    wst4 tagsW2 s1W2 s2W2 heapW2 bNW2 b1W2 b2W2 bCW2)) = (false, true, none) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- RW3 (control): 1.9.5p2 FINISHES on W3 (T: done at step 1358). -/
theorem fxW3_v : verdict (runIR 4000 (.run (lowerT (eW e_fx bNW3 b1W3 b2W3 bCW3)) [] [],
    wst4 tagsW3 s1W3 s2W3 heapW3 bNW3 b1W3 b2W3 bCW3)) = (false, true, none) := by
  decide +kernel

/-! ## The refutations: no triple holds for 1.9.5p1's W term at W1 or W2, whatever the postcondition -/

/-- CVE-2021-3156 in the term: from the four regions holding W1 (an argument ending in a backslash), no postcondition is
  provable for sudo 1.9.5p1's set_cmnd W twin. DECLARED: NewArgv holds TAGS, not addresses (T's --in-tag). -/
theorem vu_refuted_W1 (Q : Atom₂ → Assn) :
    ¬ Triple (P4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1) (eW e_vu bNW1 b1W1 b2W1 bCW1) Q :=
  refute_of_stuck_e _ _ _ frag_vuW1 preW1.1 preW1.2 4000 (stuckB_of_verdict vuW1_v) Q

/-- The same at W2 (a lone backslash, then a second argument). DECLARED: NewArgv holds TAGS, not addresses. -/
theorem vu_refuted_W2 (Q : Atom₂ → Assn) :
    ¬ Triple (P4 tagsW2 s1W2 s2W2 heapW2 bNW2 b1W2 b2W2 bCW2) (eW e_vu bNW2 b1W2 b2W2 bCW2) Q :=
  refute_of_stuck_e _ _ _ frag_vuW2 preW2.1 preW2.2 4000 (stuckB_of_verdict vuW2_v) Q

end Brownfield.SRW

#print axioms Brownfield.SRW.preW1
#print axioms Brownfield.SRW.preW2
#print axioms Brownfield.SRW.frag_vuW1
#print axioms Brownfield.SRW.frag_vuW2
#print axioms Brownfield.SRW.vuW1_v
#print axioms Brownfield.SRW.vuW2_v
#print axioms Brownfield.SRW.vuW3_v
#print axioms Brownfield.SRW.fxW1_v
#print axioms Brownfield.SRW.fxW2_v
#print axioms Brownfield.SRW.fxW3_v
#print axioms Brownfield.SRW.vu_refuted_W1
#print axioms Brownfield.SRW.vu_refuted_W2
