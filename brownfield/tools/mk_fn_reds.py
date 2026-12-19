#!/usr/bin/env python3
"""mk_fn_reds.py OUT: one Lean file with the controls PB1, PB2 and PB3 of PREDICTIONS-PARAMS.md, and the sizes for PA6. The texts are the committed files', changed by anchored replacements.
Expected errors, 3 in all:
  PB1  after a `store` the depth grows by one word, in `inC` and in `okC`: `rel_step` (1). The unchanged text beside it has none
  PB2  crc and len exchanged in the list of words: the kernel's comparison (1)
  PB3  reads one word too deep: `okC` is false, which is proved, and the comparison fails (1)"""
import os
import sys

B = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'Brownfield')
t = open(os.path.join(B, 'Params.lean'), encoding='utf-8').read()
i, j, k = t.index('/-! ## The program with its arguments put in -/'), t.index('/-! ## Finding P'), t.index('/-! ## Operands -/')
m = t.index('/-- A run from the first of two related states')
text = t[i:j] + t[k:m]
bad = text
for a, b in (('| d, .store off i v k => .store off (inO xs d i) (inO xs d v) (inC xs (d + 2) k)', '| d, .store off i v k => .store off (inO xs d i) (inO xs d v) (inC xs (d + 1) k)'),
             ('okO n d i && okO n d v && okC n (d + 2) k', 'okO n d i && okO n d v && okC n (d + 1) k')):
    assert bad.count(a) == 1, a
    bad = bad.replace(a, b)
low = '(lower2T Γc (eTy crc len) []).1'
marks = '[BitVec.ofInt 64 1000001, BitVec.ofInt 64 1000003]'
r = 'set_option maxRecDepth 200000 in\n'
out = f'''import Brownfield.S2B.FnCv

/-! Same: the unchanged text -/
namespace Same
open VIRC VIRL1 VIRL2 X86 S3
{text}
end Same

/-! PB1 -/
namespace PB1
open VIRC VIRL1 VIRL2 X86 S3
{bad}
end PB1

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE
/-! PB2 -/
{r}theorem pb2 (crc len : Int) : PA.inC [BitVec.ofInt 64 len, BitVec.ofInt 64 crc] 4 cvFnP = FR.optC {low} := by by_kernel
/-! PB3 -/
def deep : WCode := PA.outC {marks} 5 (FR.optC (lower2T Γc (eTy 1000001 1000003) []).1)
{r}theorem pb3_ok : PA.okC 2 4 deep = false := by by_kernel
{r}theorem pb3 (crc len : Int) : PA.inC [BitVec.ofInt 64 crc, BitVec.ofInt 64 len] 4 deep = FR.optC {low} := by by_kernel
#print axioms pb3_ok
#print axioms Same.rel_step
end Brownfield.S2BX
'''
open(sys.argv[1], 'w', encoding='utf-8').write(out)
