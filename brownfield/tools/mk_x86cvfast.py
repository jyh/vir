"""mk_fast.py STEPS.lean OUT: S2B/X86CvFast.lean from S2B/X86CvSteps.lean, by anchored replacements: the new program in place of the old one."""
import sys
t = open(sys.argv[1], encoding='utf-8').read()


def sub(a, b, n=1):
    global t
    assert t.count(a) == n, (a[:70], t.count(a))
    t = t.replace(a, b)


i = t.index("theorem crc32_x86_steps ")
stmt = t[i:t.index(":= by\n", i)]
OLD2, OLD1 = "(lower2T Γc (eTy crc len) []).2", "(lower2T Γc (eTy crc len) []).1"
new = stmt.replace("theorem crc32_x86_steps ", "theorem crc32_x86_fast ")
j = new.index("VIRC.B.VRel ")
head, tail = new[:j], new[j:]
assert head.count(OLD2) == 4 and head.count(OLD1) == 4 and tail.count(OLD2) == 1, (head.count(OLD2), head.count(OLD1), tail.count(OLD2))
head = head.replace(OLD2, "(fTbl crc len)").replace(OLD1, "(fMain crc len)")
assert head.count("22247 + 939 * ") == 1
head = head.replace("22247 + 939 * ", "3458 + 296 * ")
HEAD = '''/-
  STATUS-vir row 994 (PREDICTIONS-FIELD-READS): zlib's crc32_z, compiled, and then passed through `optC` (FieldReads.lean), which removes the copies of
  its field reads. The program has 3,210 instructions where the old one has 16,302, and it reaches the CRC-32 of its buffer within `3458 + 296 * len` steps
  of the x86 model, where the old one's number is 22247 + 939 * len.
  `crc32_x86_fast`'s premises are those of `crc32_x86_steps` with the new program, `fTbl` and `fMain`, in place of the old one. Its statement is written by a
  script from that one.
-/
import Brownfield.FieldReads
import Brownfield.S2B.X86CvSteps

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB
open Brownfield.CRS (crc32Val)

/-- The new program: the compiled one after the pass. -/
def fTbl (crc len : Int) : Table := FR.optT (lower2T Γc (eTy crc len) []).2
def fMain (crc len : Int) : WCode := FR.optC (lower2T Γc (eTy crc len) []).1

/-- The claims, label by label, as `cvT` has them for the old program. -/
def fT : List NS.Ent :=
  [⟨2, 3373, 296, 0, 2 ^ 64⟩, ⟨5, 248, 0, 0, 2 ^ 64⟩, ⟨5, 3289, 296, 0, 2 ^ 64⟩, ⟨5, 3154, 296, 0, 2 ^ 64⟩, ⟨5, 3005, 296, 8, 2 ^ 64⟩,
    ⟨5, 713, 624, 0, 7⟩, ⟨5, 561, 624, 0, 7⟩, ⟨5, 367, 624, 1, 7⟩, ⟨5, 367, 0, 0, 2 ^ 64⟩, ⟨5, 156, 0, 0, 2 ^ 64⟩]

def fP : NS.Par := ⟨1, 0, 12, fT⟩

set_option maxRecDepth 200000 in
theorem f_len (crc len : Int) : (fTbl crc len).length = fP.nt := by by_kernel

set_option maxRecDepth 200000 in
theorem f_body (crc len : Int) : (fTbl crc len)[fP.idx]? = some (true, FR.optC (cvBody crc len)) := by by_kernel

set_option maxRecDepth 200000 in
/-- The checker, unchanged, accepts all ten claims about the new program. -/
theorem f_labels (crc len : Int) : NS.labels fP (FR.optC (cvBody crc len)) fP.T 0 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem f_start (crc len : Int) : NS.start fP (fMain crc len) 4 = some (82, 0, BitVec.ofInt 64 len) := by by_kernel

set_option maxRecDepth 200000 in
/-- The new program needs no more room than the old one. -/
theorem f_roomy (crc len : Int) : RT.roomy 12 258 1 (fTbl crc len) (fMain crc len) 4 = true := by by_kernel

/-- Every run of the new word program costs at most 3,455 + 296 * len. -/
theorem f_cheap (crc len : Int) (ρ₀ : List W) (hn : ρ₀.length = 4) (m : WMem) :
    NS.Cheap (fTbl crc len) (3455 + 296 * (BitVec.ofInt 64 len).toNat) (.run (fMain crc len) ρ₀ [], m) := by
  have h := NS.cheap_main (f_len crc len) (f_body crc len) (f_labels crc len) (f_start crc len)
    (e := ⟨2, 3373, 296, 0, 2 ^ 64⟩) rfl (Nat.zero_le _) (le_of_lt (BitVec.ofInt 64 len).isLt) hn m
  intro n W₁ hr
  obtain ⟨t, h1, h2⟩ := h n W₁ hr
  exact ⟨t, by simp only at h1; omega, h2⟩

/-- **crc32_x86_fast.** From any buffer and any length within it, the new program reaches, after at most 3,458 + 296 * len steps of the x86 model, a
    state that holds the CRC-32 of the buffer as its answer. It says nothing of the machine's memory besides. -/
'''
proof = t[t.index(":= by\n", i):t.index("end Brownfield.S2BX")]


def psub(a, b, n=1):
    global proof
    assert proof.count(a) == n, (a[:70], proof.count(a))
    proof = proof.replace(a, b)


psub("  obtain ⟨t, ht, hcost⟩ := cv_cheap crc len _ rfl _ _ _ hrun\n  rcases NS.s3_refines_n\n",
     "  have hnew := FR.opt_run hrun (by simp)\n  obtain ⟨t, ht, hcost⟩ := f_cheap crc len _ rfl _ _ _ hnew\n  rcases FR.s3_refines_opt\n")
psub("(cv_hT crc len) (envRel_cap2 hg hb) hL' hM hNF hk) hcost with", "(cv_hT crc len) (envRel_cap2 hg hb) hL' hM hNF hk) hrun hcost with")
psub("(RT.roomy_noRes (cv_roomy crc len) rfl hEnv hStk j Wr hW)", "(RT.roomy_noRes (f_roomy crc len) rfl hEnv hStk j Wr hW)")
END = '''set_option maxRecDepth 200000 in
/-- PX3: one step less for a byte, and the checker refuses. -/
theorem f_px3 (crc len : Int) : NS.labels ⟨1, 0, 12, fT.map fun e => { e with b := if e.b = 296 then 295 else e.b }⟩ (FR.optC (cvBody crc len))
    (fT.map fun e => { e with b := if e.b = 296 then 295 else e.b }) 0 = false := by by_kernel

end Brownfield.S2BX

#print axioms Brownfield.S2BX.f_labels
#print axioms Brownfield.S2BX.f_roomy
#print axioms Brownfield.S2BX.crc32_x86_fast
#print axioms Brownfield.S2BX.f_px3
'''
open(sys.argv[2], 'w', encoding='utf-8').write(HEAD + head + tail + proof + END)
