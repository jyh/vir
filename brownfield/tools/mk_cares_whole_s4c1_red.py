#!/usr/bin/env python3
"""mk_cares_whole_s4c1_red.py — STATUS-vir row 792 S4c-1 (PREDICTIONS-CARES-WHOLE-S4C-1): the RED file, spliced from the
green text so nothing in it is retyped. queryW0 is taken whole and renamed queryW0_tag, with ONE statement change:
*bufp claims query's tag + 1. It refuses unless the statement text and the name each occur once.
usage: python3 -I tools/mk_cares_whole_s4c1_red.py Brownfield/GreenCaresWholeJS4c1.lean OUT   (OUT must not exist)"""
import sys
src, out = sys.argv[1], sys.argv[2]
s = open(src, encoding='utf-8').read()
a = s.index('/-- The WHOLE of ares_create_query 1.12.0')
b = s.index('\nend\n\nend Brownfield.WJ\n')
thm = s[a:b]
old = "(Function.update gB (bufp + 0) ((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.2.1 : Int))"
new = "(Function.update gB (bufp + 0) (((CWS.query (bsR name fn z 0) s_id.toNat s_rd.toNat s_type.toNat s_dnsclass.toNat s_max_udp_size.toNat).2.2.1 : Int) + 1))"
if thm.count(old) != 1 or thm.count('theorem queryW0 ') != 1:
    sys.exit('REFUSED: the statement text or the name is not unique')
thm = thm.replace(old, new).replace('theorem queryW0 ', 'theorem queryW0_tag ')
head = '''/-
  STATUS-vir row 792 S4c-1 (PREDICTIONS-CARES-WHOLE-S4C-1): the RED file, made from GreenCaresWholeJS4c1.lean by a splice
  script (queryW0's text whole, one statement change): queryW0_tag claims *bufp holds query's tag + 1.
-/
import Brownfield.GreenCaresWholeJS4c1

namespace Brownfield.WJ.R11
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR bsN byt)

section
variable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int)

'''
open(out, 'x', encoding='utf-8').write(head + thm + '\nend\n\nend Brownfield.WJ.R11\n')
lines = (head + thm).split('\n')
hb = [i + 1 for i, l in enumerate(lines) if l.strip().startswith('· rw [hQ] <;> rfl')]
print('rw [hQ] bullets at', hb)
