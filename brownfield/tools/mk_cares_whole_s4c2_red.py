#!/usr/bin/env python3
"""mk_cares_whole_s4c2_red.py — STATUS-vir row 792 S4c-2 (PREDICTIONS-CARES-WHOLE-S4C-2): the same splice, generalised to
any theorem that a docstring follows. One theorem is taken whole, renamed NAME_tag, with *bufp claiming tag + 1.
usage: python3 -I tools/mk_cares_whole_s4c2_red.py GREEN OUT THEOREM DOCLINE STAGE NS
  (S4c-2: Brownfield/GreenCaresWholeJS4c2.lean OUT queryW1 '/-- The WHOLE of ares_create_query 1.12.0 (hardened term,
   max_udp_size ≠ 0)' 'S4c-2 (PREDICTIONS-CARES-WHOLE-S4C-2)' R12)"""
import sys
src, out, thm_name, docline, stage, ns = sys.argv[1:7]
s = open(src, encoding='utf-8').read()
a = s.index(docline)
b = s.index('\n/--', s.index('theorem %s ' % thm_name))   # the next declaration's docstring ends the theorem
thm = s[a:b]
old = "(Function.update gB (bufp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.2.1 : Int))"
new = "(Function.update gB (bufp + 0) (((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.2.1 : Int) + 1))"
if thm.count(old) != 1 or thm.count('theorem %s ' % thm_name) != 1:
    sys.exit('REFUSED: the statement text or the name is not unique in the spliced text')
thm = thm.replace(old, new).replace('theorem %s ' % thm_name, 'theorem %s_tag ' % thm_name)
head = '''/-
  STATUS-vir row 792 %s: the RED file, made from %s by a splice script (%s's text whole, one statement
  change): %s_tag claims *bufp holds query's tag + 1.
-/
import Brownfield.%s

namespace Brownfield.WJ.%s
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR bsN byt)

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int)

''' % (stage, src.split('/')[-1], thm_name, thm_name, src.split('/')[-1][:-5], ns)
body = head + thm.rstrip('\n') + '\n'
open(out, 'x', encoding='utf-8').write(body + '\nend\n\nend Brownfield.WJ.%s\n' % ns)
lines = body.split('\n')
marks = [(i + 1, l.strip()[:40]) for i, l in enumerate(lines) if l.strip().startswith('refine w55E') or
         l.strip().startswith('refine w53E')]
print('E-refines at', marks)
