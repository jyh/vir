#!/usr/bin/env python3
"""mk_fast_reds.py OUT: one Lean file with the controls FX1, FX2 and FX3 of PREDICTIONS-FIELD-READS-ALL.md, each text made from the committed files by anchored replacements.
Expected errors, 5 in all, by the section that they stand in:
  FX1  `mkDrop` keeps the old length: `wid_mkDrop` (1), and nothing else of that section; the unchanged text beside it has none
  FX2  strlcpy's new statement with one word of room less: #pass_in and #pass_out (2)
  FX3  strlcpy's new statement with the pass left out of one premise, `hNt`: its proof (1) and #pass_in (1); #pass_out says SAME
The statements of FX2 and FX3 are closed by `sorry` where only the comparison is meant."""
import os
import sys

B = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'Brownfield')


def read(*p):
    return open(os.path.join(B, *p), encoding='utf-8').read()


def cut(t, a, b):
    i = t.index(a)
    return t[i:t.index(b, i)]


def once(t, a, b):
    assert t.count(a) == 1, (t.count(a), a)
    return t.replace(a, b)


pas = cut(read('FieldReads.lean'), 'def mkTake', 'def optC ')
wids = cut(read('FieldReadsAll.lean'), 'theorem wid_mkTake', 'theorem need_mkTake')
sv = read('S2B', 'FastSv.lean')
head = cut(sv, 'open VIRC', '/-- `strlcpy_x86_reaches`')
thm = cut(sv, 'theorem strlcpy_x86_fast', 'end Brownfield.S2BX')
stmt = thm[:thm.index(' := by\n  obtain')]
hnt = '(hNt : ∀ x ∈ (FR.optT (lower2T Γs (eTyS dsize) []).2), S3.needW x.2 ≤ Ly.bufN)'
bad3 = '(hNt : ∀ x ∈ (lower2T Γs (eTyS dsize) []).2, S3.needW x.2 ≤ Ly.bufN)'
bad1 = once(pas, '| .slice off len => .slice (off + min n len) (len - n)', '| .slice off len => .slice (off + min n len) len')


def sec(name, body):
    return f'/-! {name} -/\nsection\nnamespace {name}\n{body}\nend {name}\nend\n'


S = 'Brownfield.S2BX'
out = ['import Brownfield.S2B.FastCheckA\n',
       sec('Same', 'open VIRC S3\n' + pas + wids),
       sec('FX1', 'open VIRC S3\n' + bad1 + wids),
       f'section\nnamespace {S}\n{head}\n',
       once(once(stmt, 'strlcpy_x86_fast', 'fx2'), 'hEnv : 8 * 50 ', 'hEnv : 8 * 49 ') + ' := by sorry\n',
       '#pass_in fx2 strlcpy_x86_reaches\n#pass_out fx2 strlcpy_x86_reaches\n',
       once(once(stmt, 'strlcpy_x86_fast', 'fx3'), hnt, bad3) + ' := by sorry\n',
       '#pass_in fx3 strlcpy_x86_reaches\n#pass_out fx3 strlcpy_x86_reaches\n',
       once(once(thm, 'strlcpy_x86_fast', 'fx3p'), hnt, bad3),
       '/-- The same text, unchanged: no error. -/\n' + once(thm, 'strlcpy_x86_fast', 'fx0'),
       '#pass_in fx0 strlcpy_x86_reaches\n#pass_out fx0 strlcpy_x86_reaches\n#print axioms fx0\n',
       f'end {S}\nend\n']
with open(sys.argv[1], 'w', encoding='utf-8') as f:
    f.write('\n'.join(out))
