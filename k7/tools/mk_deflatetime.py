#!/usr/bin/env python3
"""mk_deflatetime.py ROOT OUT: write k7/K7/DeflateTime.lean (s4/PREDICTIONS-S4-DEFLATE-TIME.md, step 3). `drv_iter_T`, `step_cheap` and
`deflate_x86_time` are the texts of `drv_iter_W`, `step_safe` and `deflate_x86_room` in DeflateRoom.lean by replacements, each with the number of
places that it must match. The rest is written here."""
import sys
ROOT, OUT = sys.argv[1], sys.argv[2]
src = open(f'{ROOT}/k7/K7/DeflateRoom.lean', encoding='utf-8').read()
def cut(a, b):
    i = src.index(a); j = src.index(b, i); return src[i:j]
def edit(t, es):
    for a, b, n in es:
        assert t.count(a) == n, (a, t.count(a), n); t = t.replace(a, b)
    return t
drv = cut('theorem drv_iter_W ', '\nend\n')
drv = edit(drv, [
 ('theorem drv_iter_W ', 'theorem drv_iter_T ', 1),
 ('(hnr : ∀ j Wr, WN (lower2T [tcap] e []).2 j (.run (lower2T [tcap] e []).1 ρw [], m) Wr → ¬ ResWhy L Wr.1) :',
  '(hnr : ∀ j Wr, WN (lower2T [tcap] e []).2 j (.run (lower2T [tcap] e []).1 ρw [], m) Wr → ¬ ResWhy L Wr.1)\n    {B : Nat} (hch : Cheap (lower2T [tcap] e []).2 B (.run (lower2T [tcap] e []).1 ρw [], m)) :', 1),
 ("∃ n ρw' m', 1 ≤ n ∧ AtHead", "∃ n ρw' m', n ≤ B + 14 ∧ AtHead", 1),
 ("    obtain ⟨mm, ⟨-, hR3⟩ | ⟨Wr, Wr', j, hj, -, hwhy, -, -⟩⟩ :=\n      s3_refines_from_s2S (b := true)",
  "    obtain ⟨t, ht, hWC⟩ := hch _ _ hWN\n    rcases\n      s3_refines_t (b := true)", 1),
 ('(fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWN\n', '(fun hc => by subst hCdef; simp [ctxOf, ctxOfB] at hc) hWC with ⟨mm, hmm, hR3⟩ | ⟨j, Wr, hj, hwhy⟩\n', 1)])
dfl = cut('theorem deflate_x86_room ', '\nend\n')
dfl = edit(dfl, [
 ('theorem deflate_x86_room ', 'theorem deflate_x86_time ', 1),
 ("∃ n ρw' m', k ≤ n ∧ AtHead", "∃ n ρw' m', n ≤ k * 4320 ∧ AtHead", 1),
 ('exact ⟨0, _, _, le_refl _, hA,', 'exact ⟨0, _, _, Nat.zero_le _, hA,', 1),
 ('        have hnr : ∀ j Wr,', '        have hinv : (∀ j Wr,', 1),
 ('¬ ResWhy L Wr.1 := by\n', '¬ ResWhy L Wr.1) ∧\n            Cheap (lower2T [tcap] stepT []).2 4306 (.run (lower2T [tcap] stepT []).1 ρw\' [], m\') := by\n', 1),
 ("          exact fun j Wr hr => within_noRes (step_safe hw (by unfold L0; omega) hI.1 hm' j Wr hr) hEnv hStk\n",
  "          exact ⟨fun j Wr hr => within_noRes (step_safe hw (by unfold L0; omega) hI.1 hm' j Wr hr) hEnv hStk,\n            step_cheap hw (by unfold L0; omega) hI.1 hm'⟩\n", 1),
 ('          drv_iter_W stepT', '          drv_iter_T stepT', 1),
 (" hA' hnr\n", " hA' hinv.1 hinv.2\n", 1)])
saf = cut('theorem step_safe {b', '\n/-! ## The driver -/')
saf = edit(saf, [
 ('theorem step_safe {b', 'theorem step_cheap {b', 1),
 ('    Safe (lower2T [tcap] stepT []).2 41 10 (.run', '    Cheap (lower2T [tcap] stepT []).2 4306 (.run', 1),
 ('refine step_safe_words ', 'refine step_cheap_words ', 1)])
out = '''/-
  O95, STATUS-vir 982 (s4/PREDICTIONS-S4-DEFLATE-TIME.md, step 3): a running time for the compiled DEFLATE. `deflate_x86_room` says that the machine
  is at the loop head for the k-th time after some number of steps; here the number is at most 4,320 k.
    bit_costs          the 2,048 closed calls cost at most 3,975 machine steps each, checked by the kernel in eight parts
    step_cheap         one step's word run costs at most 4,306: mode TABLE with its call; every other mode costs at most 1,021
    drv_iter_T         one turn of the driver's loop: the call, the entry stub (3) and the loop's tail (10) make it 14 more
    deflate_x86_time   the k-th visit to the loop head is within 4,320 k steps
  `drv_iter_T`, `step_cheap` and `deflate_x86_time` are the texts of `drv_iter_W`, `step_safe` and `deflate_x86_room` (DeflateRoom.lean) by counted
  replacement. Nothing proved is edited.
-/
import K7.DeflateRoom
import K7.TimeRun

namespace K7

section
open VIRC VIRL1 VIRL2 X86 S3 K5

set_option maxHeartbeats 1000000 in
open VIRL1 VIRL2 in
/-- **drv_iter_T.** `drv_iter_W` with its machine steps: at most B + 14, if every word run of the step costs at most B. Names no program. -/
''' + drv + '''
end

section
open VIRL1 VIRL2 VIRC VIRDeflate VIRDeflate.Step K5

/-! ## What one step costs -/

theorem others_cost : tcost 4 others = 988 := by decide +kernel
theorem tabRest_cost : tcost 4 tabRest = 227 := by decide +kernel

/-- The run of the call for byte tb and bit ti answers with one word, for at most 3,975 machine steps. -/
def bitCost (tb ti : Nat) : Bool :=
  match runB stepTbl 200 3975 bitB [BitVec.ofNat 64 tb, BitVec.ofNat 64 ti, 0] [] with
  | some [_] => true
  | _ => false

/-- The 256 runs for bit ti. -/
def bitsCost (ti : Nat) : Bool := (List.range 256).all fun tb => bitCost tb ti

''' + ''.join(f'theorem cost{i} : bitsCost {i} = true := by by_kernel\n' for i in range(8)) + '''
/-- **bit_costs.** All 2,048 of them. -/
theorem bit_costs : ∀ ti : Nat, ti < 8 → bitsCost ti = true
''' + ''.join(f'  | {i}, _ => cost{i}\n' for i in range(8)) + '''  | _ + 8, h => absurd h (by omega)

theorem bit_cost {tb ti : Nat} (h1 : tb < 256) (h2 : ti < 8) :
    ∃ w, runB stepTbl 200 3975 bitB [BitVec.ofNat 64 tb, BitVec.ofNat 64 ti, 0] [] = some [w] := by
  have h := List.all_eq_true.mp (bit_costs ti h2) tb (List.mem_range.mpr h1)
  unfold bitCost at h
  split at h
  · rename_i w hw; exact ⟨w, hw⟩
  · simp at h

/-- Every word run of one step costs at most 4,306, if in mode 0 the two counters are in range. -/
theorem step_cheap_words {a len : W} {m : WMem} (h : m (cellAddr a 0) = 0 → ∃ tb ti : Nat, tb < 256 ∧ ti < 8 ∧
    m (cellAddr a 18) = BitVec.ofNat 64 tb ∧ m (cellAddr a 19) = BitVec.ofNat 64 ti) :
    Cheap (lower2T [tcap] stepT []).2 4306 (.run (lower2T [tcap] stepT []).1 [a, len] [], m) := by
  rw [main_shape, table_shape]
  refine cheap_mono (cheap_load (B := 4288) rfl rfl rfl ?_) (Nat.le_of_eq (by by_kernel))
  refine cheap_mono (cheap_ite (B := 4273) (b := decide (m (cellAddr a 0) = 0)) rfl (fun h0 => ?_) (fun _ => ?_)) (Nat.le_of_eq (by by_kernel))
  · obtain ⟨tb, ti, h1, h2, e1, e2⟩ := h (of_decide_eq_true h0)
    refine cheap_mono (cheap_load (B := 4255) rfl rfl rfl ?_) (Nat.le_of_eq (by by_kernel))
    refine cheap_mono (cheap_load (B := 4237) rfl rfl rfl ?_) (Nat.le_of_eq (by by_kernel))
    rw [e1, e2]
    refine cheap_mono (cheap_letE (B := 4230) ?_) (Nat.le_of_eq (by by_kernel))
    refine cheap_mono (cheap_app (B := 4202) (b := bitB) rfl rfl rfl ?_) (Nat.le_of_eq (by by_kernel))
    obtain ⟨w, hw⟩ := bit_cost h1 h2
    refine cheap_mono (cheap_run (B' := 227) (K := []) 200 3975 bitB _ [] [w] hw m ?_) (by decide)
    have hs := cheap_static (tbl := stepTbl) (c := tabRest) (ρ := [w] ++ [BitVec.ofNat 64 ti, BitVec.ofNat 64 tb, m (cellAddr a 0), a, len]) (k := []) (m := m)
      tabRest_noCall.1 (by simp)
    rw [show stepTbl.length = 4 from rfl, tabRest_cost] at hs
    exact hs
  · have hs := cheap_static (tbl := stepTbl) (c := others) (ρ := [m (cellAddr a 0), a, len]) (k := []) (m := m) others_noCall.1 (by simp)
    rw [show stepTbl.length = 4 from rfl, others_cost] at hs
    exact cheap_mono hs (by decide)

/-- **step_cheap.** From a store with DEFLATE's invariant, every word run of one step costs at most 4,306 machine steps. -/
''' + saf + '''
/-! ## The driver -/

set_option maxHeartbeats 1000000 in
open S3 X86 in
/-- **deflate_x86_time.** `deflate_x86_room` with the number of steps: for every k with `iterS p k (initStore …) = some σ` the machine is at the
    loop head, with its memory related to σ, after at most 4,320 k steps. -/
''' + dfl + '''
end

end K7

#print axioms K7.drv_iter_T
#print axioms K7.bit_costs
#print axioms K7.step_cheap
#print axioms K7.deflate_x86_time
'''
open(OUT, 'w', encoding='utf-8').write(out)
