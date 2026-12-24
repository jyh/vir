#!/usr/bin/env python3
"""mk_count_frame.py — row 1139 (PREDICTIONS-CARES-COUNT-FRAME): the count's run leaves the cells of a second store, in four files.

  X86KvFrame.lean        `union_cell_right` (new text) and a twin of the three theorems of Brownfield/S2B/X86KvOut.lean with ONE more clause: every
                         cell of the second store σf reads back at the done state as the number that σf holds. The theorems' texts are CUT from
                         X86KvOut.lean and changed at the names, at the conclusion and at the one proof that reads cells back.
  RanKvFrame.lean        the store of two regions with a second region of at most 2^32 cells (the eight lemmas of Brownfield/S2B/RanUp.lean's
                         section, CUT, the bound changed from 2^20); `callKf` (RanUp.lean's `callR`, CUT, with the count's two argument words);
                         `kv_ran_frame` (Brownfield/S2B/RanKv.lean's `kv_ran`, CUT, with the buffer's region as the second store and one clause).
  TwoPassFrame.lean      `two_pass_frame` (Brownfield/S2B/TwoPass.lean's `two_pass`, CUT, with "as they were before the first pass" where it has
                         "as the count's run left them"), and two closed calls on `cpu2` (new text).
  TwoPassFrameReds.lean  two mutants, one namespace each: R1 `kv_ran_frame` with "what it held PLUS ONE"; R2 the closed call with a 0 behind the
                         buffer after the writer with checks. In each the proof is the module's.
Every anchor is asserted to occur the stated number of times and printed. The tool has no compare mode: the files' custody is their build logs.

usage: python3 -I tools/mk_count_frame.py BROWNFIELD_DIR OUTDIR   (OUTDIR must exist; each of the four files is opened 'x')"""
import os
import sys

bf, outdir = sys.argv[1:3]


def read(*p):
    return open(os.path.join(bf, *p), encoding='utf-8').read()


def edit(t, old, new_, n=1):
    assert t.count(old) == n, 'anchor occurs %d times, not %d: %r' % (t.count(old), n, old[:90])
    print('  edit x%d: %r -> %r' % (n, old[:60], new_[:60]))
    return t.replace(old, new_)


def cut(src, a, b):
    """The text of src from its one occurrence of a up to (not with) the next occurrence of b."""
    assert src.count(a) == 1, (a, src.count(a))
    i = src.index(a)
    return src[i:src.index(b, i)]


def put(name, text):
    assert not text.endswith('\n\n') and text.endswith('\n')
    open(os.path.join(outdir, name), 'x', encoding='utf-8').write(text)
    print('wrote %s: %d lines' % (name, text.count('\n')))


# ---------------------------------------------------------------- 1. X86KvFrame.lean
print('X86KvFrame.lean')
ko = read('Brownfield', 'S2B', 'X86KvOut.lean')
opens_x = cut(ko, 'namespace Brownfield.S2BX\n', '\n\n')
t1 = cut(ko, 'theorem cares_count_x86_out (name', '\n\n')
t2 = cut(ko, 'theorem cares_count_x86_out_total (name', '\n\n')
t3 = cut(ko, 'theorem cares_count_x86_out_reaches (name', '\n\nend Brownfield.S2BX')
CLAUSE = (' ∧\n          ∀ (q : Int) (nq j : Nat) (v : Int), σf.R.lookup q = some nq → j < nq → σf.H.lookup (q + (j : Int)) = some v →\n'
          '            (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay q) (BitVec.ofNat 64 j)) 8 = BitVec.ofInt 64 v)')


def frame_stmt(t, k):
    t = edit(t, 'cares_count_x86_out', 'cares_count_x86_frame', k)
    t = edit(t, '          ∀ i : Nat, i < Ln → (X86.runP p mm cpu)', '          (∀ i : Nat, i < Ln → (X86.runP p mm cpu)')
    return edit(t, 'BitVec.ofInt 64 (fn (name + (i : Int))))', 'BitVec.ofInt 64 (fn (name + (i : Int))))' + CLAUSE)


t1 = frame_stmt(t1, 1)
t1 = edit(t1, 'obtain ⟨hval, σq, -, hσ\', hQ⟩ :=', 'obtain ⟨hval, σq, hdq, hσ\', hQ⟩ :=')
t1 = edit(t1, '  · refine ⟨mm, .inl ⟨ws, m\', hR, hv, fun i hi => ?_⟩⟩\n'
              '    obtain ⟨hRq, hHq⟩ := regionAt_cell (σf := σf) hQ hi\n'
              '    rw [← hσ\'] at hRq hHq\n'
              '    exact S3.B.G.readback_cell hR hm\' hRR hlive hRq hi hHq\n',
          '  · refine ⟨mm, .inl ⟨ws, m\', hR, hv, fun i hi => ?_, fun q nq j v hq hj hc => ?_⟩⟩\n'
          '    · obtain ⟨hRq, hHq⟩ := regionAt_cell (σf := σf) hQ hi\n'
          '      rw [← hσ\'] at hRq hHq\n'
          '      exact S3.B.G.readback_cell hR hm\' hRR hlive hRq hi hHq\n'
          '    · obtain ⟨hRq, hHq⟩ := union_cell_right hdq hq hc\n'
          '      rw [← hσ\'] at hRq hHq\n'
          '      exact S3.B.G.readback_cell hR hm\' hRR hlive hRq hj hHq\n')
t2 = frame_stmt(t2, 2)
t3 = frame_stmt(t3, 2)
x86 = ('''/-
  Row 1139 (PREDICTIONS-CARES-COUNT-FRAME): THE COUNT OF c-ares 1.11.0 AT x86 LEAVES THE CELLS OF A SECOND STORE. The three theorems of X86KvOut.lean take a second store σf beside the name's region and say nothing of it. Here each has ONE more clause: at the done state, every cell of σf reads back from the CPU's memory as the number that σf holds. The source theorem keeps σf (`kv_value_typed`: the final store is a store σq with σf beside it, the two disjoint), and X86KvOut.lean drops that fact; here it is used.
  GENERATED by tools/mk_count_frame.py from S2B/X86KvOut.lean's three theorems (binders unchanged); do not edit.
  What it does NOT say: anything of a cell that is in neither store (the stack, the environment, the answer's cell beyond R3's own words); that σf's cells held those numbers in the CPU's memory BEFORE the run (that is the premise `DriverCall`, and RanKvFrame.lean says it of a machine). A run may end at a resource exit, of whose cells nothing is said; only `_reaches` leaves that way out.
-/
import Brownfield.S2B.X86KvOut

''' + opens_x + '''

/-- **union_cell_right.** A region's entry and a cell of the RIGHT store of a disjoint union are the union's. (`regionAt_cell` is the left store's.) -/
theorem union_cell_right {σq σf : Store} (hd : Store.Disj σq σf) {q : Int} {n : Nat} (hq : σf.R.lookup q = some n) {a v : Int}
    (hv : σf.H.lookup a = some v) : (σq ⊎ σf).R.lookup q = some n ∧ (σq ⊎ σf).H.lookup a = some v := by
  have hmR : q ∈ σf.R := Finmap.mem_iff.2 ⟨_, hq⟩
  have hmH : a ∈ σf.H := Finmap.mem_iff.2 ⟨_, hv⟩
  constructor
  · show (σq.R ∪ σf.R).lookup q = some n
    rw [Finmap.lookup_union_right (fun h => hd.2 q h hmR), hq]
  · show (σq.H ∪ σf.H).lookup a = some v
    rw [Finmap.lookup_union_right (fun h => hd.1 a h hmH), hv]

/-- **cares_count_x86_frame.** `cares_count_x86_out` with the cells of the second store: at the done state the name's cells hold what they held at the call, AND every cell of σf (a region q of nq cells in σf, its cell j holding v) reads back as v. Nothing is said of a cell that is in neither store. -/
''' + t1 + '''

/-- `cares_count_x86_frame` with the run discharged. -/
''' + t2 + '''

/-- **The compiled count REACHES its answer, the name is as it was, and so is every cell of the second store.** No run is assumed, and no other way to stop is left. Nothing is said of a cell that is in neither store. -/
''' + t3 + '''

end Brownfield.S2BX

#print axioms Brownfield.S2BX.union_cell_right
#print axioms Brownfield.S2BX.cares_count_x86_frame
#print axioms Brownfield.S2BX.cares_count_x86_frame_total
#print axioms Brownfield.S2BX.cares_count_x86_frame_reaches
''')
put('X86KvFrame.lean', x86)

# ---------------------------------------------------------------- 2. RanKvFrame.lean
print('RanKvFrame.lean')
ru = read('Brownfield', 'S2B', 'RanUp.lean')
rk = read('Brownfield', 'S2B', 'RanKv.lean')
SEC = ('section\nvariable {l : List Nat} {Lu : Nat} {ret0 : W} {s : X86.Cpu} (hl : 0 < l.length) (hl2 : l.length ≤ 2 ^ 20) (hu : 0 < Lu) '
       '(hu2 : Lu ≤ 2 ^ 20)\ninclude hl hl2 hu hu2\n')
sec = cut(ru, SEC, '/-- **From the raw cells to the theorems\' `DriverCall`.** -/')
sec = edit(sec, '(hu2 : Lu ≤ 2 ^ 20)', '(hu2 : Lu ≤ 2 ^ 32)')
for nm in ('apR', 'wfR', 'sepR', 'plR', 'clR', 'lookFr', 'lookUa', 'inv'):
    assert sec.count('\ntheorem %s ' % nm) == 1, nm
assert sec.count('\ntheorem ') == 8, sec.count('\ntheorem ')
call = cut(ru, 'theorem callR (hb', '\n\nend\n')
call = edit(call, 'theorem callR (hb : ∀ b ∈ l, b < 256) (stub : W) (h : Called l Lu ret0 s) :\n'
                  '    S3.DriverCall (layU stub ret0 (VIRBridge.Live (stR l Lu s) scaleLay)) [scaleLay fr, BitVec.ofNat 64 l.length, scaleLay ua, '
                  'BitVec.ofNat 64 Lu] (scaleMem (stR l Lu s)) s where',
            'theorem callKf (hb : ∀ b ∈ l, b < 256) (stub : W) (h : CalledK l ret0 s) :\n'
            '    S3.DriverCall (S2BRan.layU stub ret0 (VIRBridge.Live (stR l Lu s) scaleLay)) [scaleLay fr, BitVec.ofNat 64 l.length] '
            '(scaleMem (stR l Lu s)) s where')
call = edit(call, '    | 2, _ => rw [layUa]; exact h.arg2\n    | 3, _ => exact h.arg3\n    | n + 4, h =>', '    | n + 2, h =>')
call = edit(call, 'show env0.toNat + 8 * 4 ≤ envTop.toNat', 'show env0.toNat + 8 * 2 ≤ envTop.toNat')
opens_k = cut(rk, 'namespace Brownfield.S2BRanK\n', '\n\n')
opens_k = edit(opens_k, 'namespace Brownfield.S2BRanK\n', 'namespace Brownfield.S2BRanKF\n')
opens_k = edit(opens_k, 'open Brownfield.S2BRan (envLo envTop env0 stkLo rsp0 fr regF regF_at layFr ffL Called)\n',
               'open Brownfield.S2BRan (envLo envTop env0 stkLo rsp0 fr ua regF regF_at layFr layUa ffL fuS)\n'
               'open Brownfield.S2BRanK (baseK CKr PKr bytesK_le hcanonK stubK need_main need_tbl CalledK cnt_word)\n')
kv = cut(rk, 'theorem kv_ran {ilen', '\n\n')


def qual(t):
    """`stR` is written `S2BRan.stR`: in a namespace under `Brownfield` the bare name is `Brownfield.stR` (Green.lean), whatever is opened."""
    n = t.count('(stR ')
    assert n > 0 and t.count('stR') == n, (n, t.count('stR'))
    print('  qualified: (stR -> (S2BRan.stR, x%d' % n)
    return t.replace('(stR ', '(S2BRan.stR ')


def kv_frame(kv, rhs):
    """`kv_ran` with the buffer's region as a second store; rhs is what a cell of the buffer is said to hold after the run."""
    kv = edit(kv, 'theorem kv_ran {ilen', 'theorem kv_ran_frame {ilen')
    kv = edit(kv, '(hK : cntL nm < 2 ^ 31)\n', '(hK : cntL nm < 2 ^ 31) (B : Nat) (hB : 0 < B) (hB2 : B ≤ 2 ^ 32)\n')
    kv = edit(kv, '      ∀ i : Nat, i < (nm ++ 0 :: r).length → (X86.runP (PKr ilen) n s)', '      (∀ i : Nat, i < (nm ++ 0 :: r).length → (X86.runP (PKr ilen) n s)')
    kv = edit(kv, '= BitVec.ofNat 64 ((nm ++ 0 :: r).getD i 0) := by\n',
              '= BitVec.ofNat 64 ((nm ++ 0 :: r).getD i 0)) ∧\n'
              '      ∀ i : Nat, i < B → (X86.runP (PKr ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = ' + rhs + ' := by\n')
    kv = edit(kv, '  have hw := wfK hl\n', '  have hw := wfR (s := s) hl hl2 hB hB2\n')
    kv = edit(kv, '  have hpl := plK hl2\n', '  have hpl := plR (s := s) hl hl2 hB hB2\n')
    kv = edit(kv, '  have hcl := clK hb\n', '  have hcl := clR (s := s) hl hl2 hB hB2 hb\n')
    kv = edit(kv, '  have hlo : ∀ p n, (stK (nm ++ 0 :: r)).R.lookup p = some n → fr ≤ p := fun p n hp => by\n'
                  '    obtain ⟨rfl, -⟩ := invK hp\n'
                  '    exact Int.le_refl _\n',
              '  have hlo : ∀ p n, (stR (nm ++ 0 :: r) B s).R.lookup p = some n → fr ≤ p := fun p n hp => by\n'
              '    rcases inv hl hl2 hB hB2 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩\n'
              '    · exact Int.le_refl _\n'
              '    · unfold fr ua; omega\n')
    kv = edit(kv, 'obtain ⟨σ\', n, ws, m\', hR, hv, hfr⟩ := Brownfield.S2BX.cares_count_x86_out_reaches fr',
              'obtain ⟨σ\', n, ws, m\', hR, hv, hfr, hfb⟩ := Brownfield.S2BX.cares_count_x86_frame_reaches fr')
    kv = edit(kv, '    (stK (nm ++ 0 :: r)) Store.empty (regF_at _ _ _) (disj_empty _) (by rw [union_empty]; exact hw) (by rw [union_empty]; exact hpl) '
                  '(by rw [union_empty]; exact hcl)\n    (by rw [union_empty]; exact lookK)\n',
              '    (regF fr (nm ++ 0 :: r).length (ffL (nm ++ 0 :: r))) (regF ua B (fuS s)) (regF_at _ _ _)\n'
              '    (disj_of_apart (wf_region hl (regF_at _ _ _)) (wf_region hB (regF_at _ _ _)) (apR (s := s) hl hl2 hB hB2)) hw hpl hcl\n'
              '    (lookFr (s := s) hl hl2 hB hB2)\n')
    kv = edit(kv, '(VIRBridge.Live (stK (nm ++ 0 :: r)) scaleLay)', '(VIRBridge.Live (stR (nm ++ 0 :: r) B s) scaleLay)')
    kv = edit(kv, '(cpu := s) (by rw [union_empty]; exact callKv hl hl2 hb _ h) h.rip (by rw [union_empty]; exact fun _ h => h)',
              '(cpu := s) (callKf hl hl2 hB hB2 hb _ h) h.rip (fun _ h => h)')
    kv = edit(kv, '  refine ⟨n, r1, r2, r3, r4, ?_, fun i hi => ?_⟩\n', '  refine ⟨n, r1, r2, r3, r4, ?_, fun i hi => ?_, fun i hi => ?_⟩\n')
    assert kv.endswith('  · rw [hfr i hi, ffL_at, BitVec.ofInt_natCast]'), kv[-80:]
    return qual(kv) + ('\n  · have hin : Store.InRegion (ua + (i : Int)) ua B := ⟨by omega, by omega⟩\n'
                 '    have h1 := hfb ua B i (fuS s (ua + (i : Int))) (region_lookup (regF_at ua B (fuS s))) hi (by rw [(regF_at ua B (fuS s)).2, if_pos hin])\n'
                 '    rw [layUa] at h1\n'
                 '    rw [h1]\n'
                 '    show BitVec.ofInt 64 ((s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt) = _\n'
                 '    rw [show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]')


HELD = 's.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8'
kvf = kv_frame(kv, HELD)
ran_head = ('''import Brownfield.S2B.RanKv
import Brownfield.S2B.X86KvFrame

''' + opens_k + '''

/-! ## 1. A store of two regions: the name, and B cells from the buffer's address -/

''' + qual(sec).rstrip('\n') + '''

/-- **From the raw cells to the count's `DriverCall`, with the buffer's region in the store.** The count's two argument words; `rep` covers both regions: the name's cells by `CalledK`, the buffer's by what the store was built from (the machine's own cells). -/
''' + qual(call) + '''

end

/-! ## 2. The run -/

''')
ran = ('''/-
  Row 1139 (PREDICTIONS-CARES-COUNT-FRAME): THE COUNT OF c-ares 1.11.0, CALLED AT s4/'s DATA ADDRESSES, LEAVES THE BUFFER. `kv_ran` (RanKv.lean) runs the count on a store of ONE region, the name's, and says nothing of any other cell. Here the store has a second region: B cells from the buffer's address (0x200300001000), holding whatever the machine has there. `kv_ran_frame` is `kv_ran` with one more clause: each of those B cells holds after the run what it held at the call.
  GENERATED by tools/mk_count_frame.py: the eight lemmas of part 1 and `callKf` are CUT from S2B/RanUp.lean (its section of two regions, the second region's bound 2^32 where RanUp.lean has 2^20; `callR` with the count's two argument words), `kv_ran_frame` from S2B/RanKv.lean's `kv_ran`; do not edit.
  What it does NOT say: anything of a cell that is not the name's, the status cell, the answer cell or one of the B cells (the count writes on the stack and in the environment); anything of B over 2^32; that s4/ ran this program (no byte of the count has run on a processor).
-/
''' + ran_head + '''/-- **`kv_ran_frame`: `kv_ran`, AND THE B CELLS FROM THE BUFFER'S ADDRESS ARE AS THEY WERE.** nm, r, `ilen`, ret0 and the machine s as in `kv_ran`; B is any number of cells from 1 to 2^32. Nothing is asked of the B cells: the store is built from what the machine holds there.
Then the machine comes back as `kv_ran` says (not stopped, at the return address, the status of a normal return, `cntL nm` in the answer cell, the name's cells as they were), and for every i below B the cell i from 0x200300001000 holds what it held at the call. -/
''' + kvf + '''

end Brownfield.S2BRanKF

#print axioms Brownfield.S2BRanKF.callKf
#print axioms Brownfield.S2BRanKF.kv_ran_frame
''')
put('RanKvFrame.lean', ran)

# ---------------------------------------------------------------- 3. TwoPassFrame.lean
print('TwoPassFrame.lean')
tp = read('Brownfield', 'S2B', 'TwoPass.lean')
two = cut(tp, 'theorem two_pass {ilen', '\n\n')
two = edit(two, 'theorem two_pass {ilen', 'theorem two_pass_frame {ilen')
two = edit(two, '8 = (X86.runP (PKr ilen) n1 s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧',
           '8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧')
two = edit(two, '8 = (X86.runP (PKr ilen) n1 s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 := by',
           '8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 := by')
two = edit(two, 'obtain ⟨n1, a1, a2, -, -, a5, a6⟩ := kv_ran hlen nm r h0 hr (Nat.le_of_lt hl2) hK hret0 h',
           'obtain ⟨n1, a1, a2, -, -, a5, a6, a7⟩ := kv_ran_frame hlen nm r h0 hr (Nat.le_of_lt hl2) hK (cntL nm + M + 1) (by omega) (by omega) hret0 h')
two = edit(two, '  have hC : Called (nm ++ 0 :: r)', '  have hC : S2BRan.Called (nm ++ 0 :: r)')
two = edit(two, 'fun i h1 h2 => Eq.trans (b6 i h1 h2) (glueC_over', 'fun i h1 h2 => Eq.trans (Eq.trans (b6 i h1 h2) (glueC_over')
two = edit(two, '(by have := buf_cell (i := i) (by omega); omega) (by have := buf_cell (i := i) (by omega); omega))⟩,',
           '(by have := buf_cell (i := i) (by omega); omega) (by have := buf_cell (i := i) (by omega); omega))) (a7 i (by omega))⟩,')
two = edit(two, 'n3, c1, c2, Eq.trans c3 (glueC_over', 'n3, c1, c2, Eq.trans (Eq.trans c3 (glueC_over')
two = edit(two, '(by have := buf_cell (i := cntL nm) (by omega); omega) (by have := buf_cell (i := cntL nm) (by omega); omega))⟩',
           '(by have := buf_cell (i := cntL nm) (by omega); omega) (by have := buf_cell (i := cntL nm) (by omega); omega))) (a7 (cntL nm) (by omega))⟩')
IL = 'S2BRan.S4.ilen'
K = '(X86.runP (PKr %s) n cpu2)' % IL
K1 = '(X86.runP (PKr %s) n1 cpu2)' % IL
AT = '(atW %s 3 0x500008 n1 cpu2)' % IL
U = '(X86.runP (PRu %s) n2 %s)' % (IL, AT)
C = '(X86.runP (S2BRanE.PR %s) n2 %s)' % (IL, AT)
PAT = '0xA5A5A5A5A5A5A5A5'
CELL = 'cpu2.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 %d)) 8'
kv_closed = ('theorem kv_ran_frame_closed : (cpu2.mem.readN 0x200300001000 8 = {P} ∧ cpu2.mem.readN 0x200300001008 8 = {P} ∧ cpu2.mem.readN 0x200300001010 8 = {P} ∧ '
             'cpu2.mem.readN 0x200300001018 8 = {P}) ∧\n'
             '    ∃ n, ({K}.stopped = false ∧ {K}.rip = 0x500000) ∧ {K}.mem.readN 0x200120000000 8 = 2 ∧\n'
             '      {K}.mem.readN 0x200300001000 8 = {P} ∧ {K}.mem.readN 0x200300001008 8 = {P} ∧\n'
             '      {K}.mem.readN 0x200300001010 8 = {P} ∧ {K}.mem.readN 0x200300001018 8 = {P} := by\n'
             '  obtain ⟨n, a1, a2, -, -, a5, -, a7⟩ := kv_ran_frame {IL}_ok [92, 46] [] (by decide) (by decide) (by decide) (by rw [cnt_dot]; decide) 4 (by decide) (by decide) (by decide) called2\n'
             '  rw [cnt_dot] at a5\n'
             '  have p0 : {c0} = {P} := by decide +kernel\n'
             '  have p1 : {c1} = {P} := by decide +kernel\n'
             '  have p2 : {c2} = {P} := by decide +kernel\n'
             '  have p3 : {c3} = {P} := by decide +kernel\n'
             '  exact ⟨⟨p0, p1, p2, p3⟩, n, ⟨a1, a2⟩, a5, (a7 0 (by decide)).trans p0, (a7 1 (by decide)).trans p1, (a7 2 (by decide)).trans p2, (a7 3 (by decide)).trans p3⟩'
             ).format(P=PAT, K=K, IL=IL, c0=CELL % 0, c1=CELL % 1, c2=CELL % 2, c3=CELL % 3)


def tp_closed(behind_checked):
    """The closed call of `two_pass_frame`; behind_checked is what the cell behind the buffer is said to hold after the writer with checks."""
    return ('theorem two_pass_frame_closed : (cpu2.mem.readN 0x2001000FFFF8 8 = {P} ∧ cpu2.mem.readN 0x200120000000 8 = 0 ∧\n'
            '      cpu2.mem.readN 0x200300001010 8 = {P} ∧ cpu2.mem.readN 0x200300001018 8 = {P}) ∧\n'
            '    ∃ n1, ({K1}.stopped = false ∧ {K1}.rip = 0x500000) ∧\n'
            '      {K1}.mem.readN 0x200120000000 8 = 2 ∧\n'
            '      (∃ n2, ({U}.stopped = false ∧ {U}.rip = 0x500008) ∧\n'
            '        {U}.mem.readN 0x200130000000 8 = 0 ∧\n'
            '        {U}.mem.readN 0x200120000000 8 = 3 ∧\n'
            '        {U}.mem.readN 0x200300001010 8 = 0 ∧\n'
            '        {U}.mem.readN 0x200300001018 8 = {P}) ∧\n'
            '      ∃ n2, ({C}.stopped = false ∧ {C}.rip = 0x500008) ∧\n'
            '        {C}.mem.readN 0x200130000000 8 = 1 ∧\n'
            '        {C}.mem.readN 0x200300001010 8 = {B} := by\n'
            '  obtain ⟨n1, a1, a2, ⟨n2, b1, b2, b3, -, b5, b6⟩, n3, c1, c2, c3⟩ :=\n'
            '    two_pass_frame {IL}_ok [92, 46] [] (by decide) (by decide) (by decide) on_dot 1 (by decide) (by decide) (ret0 := 0x500000) (ret1 := 0x500008) (by decide) (by decide) called2\n'
            '  rw [cnt_dot] at a2 b3 b5 b6 c3\n'
            '  have p2 : {c2} = {P} := by decide +kernel\n'
            '  have p3 : {c3} = {P} := by decide +kernel\n'
            '  refine ⟨⟨by decide +kernel, by decide +kernel, p2, p3⟩, n1, a1, a2, ⟨n2, ⟨b1.1, b1.2.1⟩, b2, b3, b5, (b6 3 (by decide) (by decide)).trans p3⟩, n3, ⟨c1.1, c1.2.1⟩, c2, ?_⟩\n'
            '  exact c3.trans p2').format(P=PAT, K1=K1, U=U, C=C, IL=IL, B=behind_checked, c2=CELL % 2, c3=CELL % 3)


OPENS_T = '''namespace Brownfield.S2BTwoF
open VIRC (W cellAddr)
open Brownfield.CS (enc)
open Brownfield.CR (endsEscL cntL enc_on on_dot cnt_dot)
open Brownfield.S2BRanH (PRu)
open Brownfield.S2BRanK (PKr CalledK)
open Brownfield.S2BRanKF (kv_ran_frame)
open Brownfield.S2BRanS (wv_own_size enc_le2)
open Brownfield.S2BTwo (glueC_over glue_called atW buf_cell cpu2 called2)'''
tpf = ('''/-
  Row 1139 (PREDICTIONS-CARES-COUNT-FRAME): THE TWO PASSES OF `ares_create_query` IN c-ares 1.11.0 (CVE-2016-5180) ON ONE MACHINE, WITH THE CELLS BEHIND THE BUFFER AS THEY WERE BEFORE THE FIRST PASS. `two_pass` (TwoPass.lean) says of the cells behind the buffer "as the count's run left them", because `kv_ran` says nothing of them. `two_pass_frame` is `two_pass` on `kv_ran_frame` (RanKvFrame.lean): those cells are compared with the machine s, the one at the count's call.
  GENERATED by tools/mk_count_frame.py: `two_pass_frame` is CUT from S2B/TwoPass.lean's `two_pass` and changed at the two right-hand sides and in the proof; the two closed calls are the tool's own text; do not edit.
  What it does NOT say: all that TwoPass.lean does not say but this one thing (no instruction performs the caller's moves; each run is of its own `Program`; the library allocates its buffer between the passes and here nothing is allocated; nothing of a name that is not on the bug). And of the cells: nothing of a cell behind the M cells, and nothing of the buffer's own cells before the second pass but in `kv_ran_frame_closed`.
-/
import Brownfield.S2B.TwoPass
import Brownfield.S2B.RanKvFrame

''' + OPENS_T + '''

/-- **`two_pass_frame`: `two_pass`, WITH "AS THEY WERE BEFORE THE FIRST PASS".** The premises are `two_pass`'s. The conclusion is `two_pass`'s but at two places: after the writer WITHOUT checks the M cells behind the one cell behind the buffer hold what they held in s, the machine at the count's call; after the writer WITH checks (status FAULT) the cell behind the buffer holds what it held in s. -/
''' + two + '''

/-! ## Closed calls on `cpu2` (TwoPass.lean's machine: the name `\\.`, a pattern in the fourth argument cell and in the four cells from the buffer's address) -/

/-- **The count of `\\.` on `cpu2` leaves the four cells from the buffer's address.** Before the call each holds the pattern; the count is back at 0x500000 with the answer 2, and each of the four holds the pattern. -/
''' + kv_closed + '''

/-- **The two passes on `\\.`, on the one machine `cpu2`, with the cells behind the buffer named before the first pass.** Before the first pass the fourth argument cell, the cell behind a buffer of two (0x200300001010) and the cell behind that one hold a pattern, and the answer cell 0. The count comes back with 2. The writer without checks comes back with a normal return and the answer 3: the cell behind the buffer holds a 0, the cell behind that one its pattern. The writer with checks comes back with the status FAULT and the cell behind the buffer holds its pattern. -/
''' + tp_closed(PAT) + '''

end Brownfield.S2BTwoF

#print axioms Brownfield.S2BTwoF.two_pass_frame
#print axioms Brownfield.S2BTwoF.kv_ran_frame_closed
#print axioms Brownfield.S2BTwoF.two_pass_frame_closed
''')
put('TwoPassFrame.lean', tpf)

# ---------------------------------------------------------------- 4. the reds
print('TwoPassFrameReds.lean')
r1 = kv_frame(kv, HELD + ' + 1')
r2 = tp_closed('0')
red = ('''/-
  REDS of row 1139 (PREDICTIONS-CARES-COUNT-FRAME). GENERATED by tools/mk_count_frame.py; do not edit.
  R1: `kv_ran_frame` saying that each of the B cells holds after the count's run what it held PLUS ONE; the proof is the module's.
  R2: the closed call of `two_pass_frame` saying that the cell behind the buffer holds a 0 after the writer WITH checks; the proof is the module's.
-/
import Brownfield.S2B.TwoPassFrame

namespace Brownfield.S2BRanKF
''' + opens_k.split('\n', 1)[1] + '''

namespace R1
/-- The MUTANT: a cell from the buffer's address holds what it held PLUS ONE. -/
''' + r1 + '''
end R1

end Brownfield.S2BRanKF

''' + OPENS_T + '''

namespace R2
/-- The MUTANT: after the writer with checks the cell behind the buffer holds a 0. -/
''' + r2 + '''
end R2

end Brownfield.S2BTwoF
''')
put('TwoPassFrameReds.lean', red)
L = red.split('\n')
s1 = [k + 1 for k, l in enumerate(L) if l.startswith('  · have hin : Store.InRegion')]
s2 = [k + 1 for k, l in enumerate(L) if l == '  exact c3.trans p2']
assert len(s1) == 1 and len(s2) == 1, (s1, s2)
print('reds: R1 at line %d (the bullet of the B cells, column 2), R2 at line %d (the last `exact`, column 2)' % (s1[0], s2[0]))
