"""mk_moveform_probe.py (STATUS-vir row 737, PREDICTIONS-T-MOVEFORM MF6): write attempts/MoveFormedProbe.lean, the S2-B checker
reading on T's OWN term for probes/movechk_formed/mc_fdiff at the hardened flags + --movechk-formed (and, as the control, without
the flag). Each term's two defs are spliced VERBATIM from T's printed file (T's header, import and namespace dropped); nothing in
them is typed here. usage: python3 -I tools/mk_moveform_probe.py TL_MF.lean TL_MC.lean OUT.lean   (OUT opened 'x')"""
import re
import sys

mf, mc, out = sys.argv[1], sys.argv[2], sys.argv[3]

def defs(path, name):
    t = open(path).read()
    i = t.index('def %s_body : Code :=' % name)
    j = t.index('\nend Brownfield')
    body = t[i:j].rstrip() + '\n'
    assert body.count('def ') == 2, body.count('def ')
    assert re.search(r'def %s\s+: Code :=' % name, body)
    return body

head = """/-
  STATUS-vir row 737, PREDICTIONS-T-MOVEFORM MF6: does the S2-B checker accept T's OWN --movechk-formed term? T's term for the
  fixture probes/movechk_formed/mc_fdiff (`(p + 20) - p`) at the hardened flags (`--layer --no-default --movechk --cap-var
  --poison-join`) + `--movechk-formed` (`tl_mc_fdiff_mf`: one formed-pointer probe) and, as the control, without the flag
  (`tl_mc_fdiff_mc`), each spliced VERBATIM from T's printed file by tools/mk_moveform_probe.py. One cap and a `bits 32` result, so
  TypedKv's Γk and kvTr fit. Each check prints its Bool, so a refusal is a reading, not an error.
-/
import Brownfield.S2B.TypedKv

namespace Brownfield.MF
open VIRC VIRL1 VIRL2 Brownfield.S2BS
open Brownfield.S2BT (retypeT)

"""
tail = """
def eMf : Tm₂ := raiseT tl_mc_fdiff_mf
def mfArg : Atom₂ :=
  match eMf with
  | .app _ x => x
  | _ => .const .unit
def mfTa : Ty₂ := (inferA Γk mfArg).getD tunit
def eTyMf : Tm₂ := retypeT (mfTa, kvTr) Γk eMf

def eMc : Tm₂ := raiseT tl_mc_fdiff_mc
def mcArg : Atom₂ :=
  match eMc with
  | .app _ x => x
  | _ => .const .unit
def mcTa : Ty₂ := (inferA Γk mcArg).getD tunit
def eTyMc : Tm₂ := retypeT (mcTa, kvTr) Γk eMc

end Brownfield.MF

open Brownfield.MF Brownfield.S2BS VIRC in
#eval (Tm.wfB 1 eMf, Tm.fnOk eMf, Tm.ok2 eMf, Tm.wfB 0 eMf, checkT Γk [true] eTyMf kvTr)
open Brownfield.MF Brownfield.S2BS VIRC in
#eval (Tm.wfB 1 eMc, Tm.fnOk eMc, Tm.ok2 eMc, Tm.wfB 0 eMc, checkT Γk [true] eTyMc kvTr)
"""
open(out, 'x').write(head + defs(mf, 'tl_mc_fdiff_mf') + '\n' + defs(mc, 'tl_mc_fdiff_mc') + tail)
print('written', out)
