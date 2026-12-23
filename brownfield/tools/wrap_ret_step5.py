#!/usr/bin/env python3
"""The step-5 change of DESIGN-WRAPPER-CODE.md (298th head): the prologue saves the caller's return address as an eighth register; the save area is 8 cells,
the driver's buffer moves to w + 2144 with bufN 15. Applied by replacement to the proved files; each replacement must hit the count given.
Run once, on the files before the change: on the changed files its counts fail, and it stops before it writes a file it has not checked."""
import sys
import os
B = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'Brownfield') + '/'
R = {
 'WrapLay.lean': [
  ('2136', '2144', 8),
  ('[2080, 2144)   the saved registers, 7 cells (region f)       [2144, 2264)  the operand buffer, 16 words',
   '[2080, 2144)   the saved registers and the return address, 8 cells (region f)   [2144, 2264)  the operand buffer, 15 words', 1),
  ('(gB w) 256 fg (fB w) 7 fs', '(gB w) 256 fg (fB w) 8 fs', 1),
  ('(gB w) 256 (fB w) 7 := by', '(gB w) 256 (fB w) 8 := by', 1),
  ('  bufN := 16\n', '  bufN := 15\n', 1),
 ],
 'WrapRep.lean': [
  ('(w + BitVec.ofNat 64 2080) m0 7) 2) 6', '(w + BitVec.ofNat 64 2080) m0 8) 2) 6', 1),
  ('Store.InRegion (fB w + i) (fB w) 7 by', 'Store.InRegion (fB w + i) (fB w) 8 by', 1),
 ],
 'WrapPro.lean': [
  ('  | 5 => .r15\n  | _ => .rsp\n', '  | 5 => .r15\n  | 6 => .rsp\n  | _ => .r9\n', 1),
  ('def proSave : List SL := .lea .r8 .rcx (BitVec.ofNat 64 2080) :: storesL .r8 savReg 7\n',
   '/-- The prologue\'s first instruction: r9 := the caller\'s return address, at [rsp]; it is saved as the eighth register (DESIGN-WRAPPER-CODE.md, step 5). -/\n'
   'def proLd : SL := .ld .r9 .rsp (BitVec.ofNat 64 0)\n'
   'def proSave0 : List SL := .lea .r8 .rcx (BitVec.ofNat 64 2080) :: storesL .r8 savReg 8\n'
   'def proSave : List SL := proLd :: proSave0\n'
   '/-- The registers after `proLd`. -/\n'
   'def rS (s : Cpu) : Regs := s.regs.set .r9 (rd s.mem (s.regs.get .rsp + BitVec.ofNat 64 0))\n\n'
   'theorem rS_ne {s : Cpu} {r : GPR} (h : r ≠ .r9) : (rS s).get r = s.regs.get r := Regs.get_set_ne _ _ _ _ (Ne.symm h)\n', 1),
  ('2136', '2144', 2),
  ('theorem pro_save (C : Ctx3) (s : Cpu) :\n'
   '    (execL C proSave s).mem = putN (fun k => s.regs.get (savReg k)) (s.regs.get .rcx + BitVec.ofNat 64 2080) s.mem 7 ∧\n'
   '      (execL C proSave s).regs = s.regs.set .r8 (s.regs.get .rcx + BitVec.ofNat 64 2080) := by\n'
   '  obtain ⟨h1, h2⟩ := execL_stores C .r8 savReg (SL.eff C (.lea .r8 .rcx (BitVec.ofNat 64 2080)) s) 7\n'
   '  refine ⟨?_, h2⟩\n'
   '  show (execL C (storesL .r8 savReg 7) (SL.eff C (.lea .r8 .rcx (BitVec.ofNat 64 2080)) s)).mem = _\n',
   'theorem pro_save0 (C : Ctx3) (s : Cpu) :\n'
   '    (execL C proSave0 s).mem = putN (fun k => s.regs.get (savReg k)) (s.regs.get .rcx + BitVec.ofNat 64 2080) s.mem 8 ∧\n'
   '      (execL C proSave0 s).regs = s.regs.set .r8 (s.regs.get .rcx + BitVec.ofNat 64 2080) := by\n'
   '  obtain ⟨h1, h2⟩ := execL_stores C .r8 savReg (SL.eff C (.lea .r8 .rcx (BitVec.ofNat 64 2080)) s) 8\n'
   '  refine ⟨?_, h2⟩\n'
   '  show (execL C (storesL .r8 savReg 8) (SL.eff C (.lea .r8 .rcx (BitVec.ofNat 64 2080)) s)).mem = _\n', 1),
  ('  exact Regs.get_set_ne _ _ _ _ (savReg_ne_r8 k).symm\n',
   '  exact Regs.get_set_ne _ _ _ _ (savReg_ne_r8 k).symm\n\n'
   '/-- **pro_save.** The eight saves, the eighth the return address that `proLd` read. -/\n'
   'theorem pro_save (C : Ctx3) (s : Cpu) :\n'
   '    (execL C proSave s).mem = putN (fun k => (rS s).get (savReg k)) (s.regs.get .rcx + BitVec.ofNat 64 2080) s.mem 8 ∧\n'
   '      (execL C proSave s).regs = (rS s).set .r8 (s.regs.get .rcx + BitVec.ofNat 64 2080) := by\n'
   '  obtain ⟨h1, h2⟩ := pro_save0 C (proLd.eff C s)\n'
   '  have hx : (proLd.eff C s).regs.get .rcx = s.regs.get .rcx := rS_ne (by decide)\n'
   '  rw [hx] at h1 h2\n'
   '  exact ⟨h1, h2⟩\n', 1),
 ],
 'WrapRun.lean': [
  ('2136', '2144', 2),
  ('  have g : ∀ r, r ≠ .r8 → (execL C proSave s0).regs.get r = s0.regs.get r := fun r hr => by\n'
   '    rw [rs]; exact Regs.get_set_ne _ _ _ _ (Ne.symm hr)\n',
   '  have g : ∀ r, r ≠ .r8 → r ≠ .r9 → (execL C proSave s0).regs.get r = s0.regs.get r := fun r hr hr9 => by\n'
   '    rw [rs, Regs.get_set_ne _ _ _ _ (Ne.symm hr)]; exact rS_ne hr9\n', 1),
  ('mem3 s0.mem s0.regs', 'mem3 s0.mem (rS s0)', 4),
  ('memF s0.mem s0.regs', 'memF s0.mem (rS s0)', 1),
 ],
 'WrapDriver.lean': [
  ('2136', '2144', 1),
 ],
}
import re
for f, rs in R.items():
    s = open(B + f, encoding='utf-8').read()
    for a, b, n in rs:
        k = s.count(a)
        if k != n:
            sys.exit(f'{f}: {a[:50]!r} found {k}, wanted {n}')
        s = s.replace(a, b)
    if f == 'WrapRun.lean':     # g takes r ≠ r9 too: every use of g gets a second proof
        s, k = re.subn(r'\bg \.(r\w+) \(by decide\)', r'g .\1 (by decide) (by decide)', s)
        print('   g uses:', k)
    open(B + f, 'w', encoding='utf-8').write(s)
    print('ok', f)
