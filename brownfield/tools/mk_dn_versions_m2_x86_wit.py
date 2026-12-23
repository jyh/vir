#!/usr/bin/env python3
"""mk_dn_versions_m2_x86_wit.py — STATUS-vir row 882: WITNESS `dn_versions_m2_v112_x86j` (S2B/X86VersionsDnM2.lean, row 881) at
D4's contents, closed in both runs and taken to both MAIN sides, and its GROUND for harness/headline_apps.py. Nothing typed:
every argument is COPIED from X86WitDn.lean's `dn_x86j_value_d4` block (v1.1.2) and X86WitDnM2.lean's `dnM2_x86j_value_d4`
block (M2); the closed runs and walks are X86WitDnRun/X86WitDnM2Run's and X86WitDnMain/X86WitDnM2Main's names.

usage: python3 -I tools/mk_dn_versions_m2_x86_wit.py --probe     writes attempts/DnVersionsX86WitProbe.lean (declared probe)
       python3 -I tools/mk_dn_versions_m2_x86_wit.py --main      writes Brownfield/S2B/X86VersionsDnM2Wit.lean and the red
                                                                  attempts/X86VersionsDnM2WitRed.lean (all opened 'x')

The two witness modules declare TWIN constants in two namespaces (`Brownfield.S2BDn.aBd` and `Brownfield.S2BDnM2.aBd`, the same
text; likewise aDd, fBd, σd, …). The joint theorem shares ONE store, so the application takes v1.1.2's common arguments
(the 22 positions before its layout) and M2's LAYOUT arguments, whose S2BDnM2 names are written qualified: they are then
checked against v1.1.2's constants by definitional unfolding. Whether that elaborates is the probe's question.
Asserted (refuse, rc 2): each block once; v1.1.2's block has 22 + 13 positional arguments and 6 named ones; M2's 25 + 13 and the
same 6 names; the common text of both blocks equal at the positions the generator does not take from M2.
The RED (--main): the file's one new kernel decision flipped, `hWDn : … = false` (as v1.1.2's walk red flipped its fuel):
the kernel proves it false at its `decide`; its two uses (the `_d4` def and the ground example) then meet `false` where
`true` is expected. THREE errors expected: the decide, and one on each application line.
"""
import os
import re
import sys

BF = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OPEN_BR = {'(': ')', '[': ']', '{': '}', '⟨': '⟩'}
NAMED = ['ilen', 'xbase', 'C', 'p', 'Ly', 'cpu']


def refuse(msg):
    print('mk_dn_versions_m2_x86_wit: REFUSED, ' + msg)
    sys.exit(2)


def group_end(text, i):
    stack = []
    for j in range(i, len(text)):
        c = text[j]
        if c in OPEN_BR:
            stack.append(OPEN_BR[c])
        elif stack and c == stack[-1]:
            stack.pop()
            if not stack:
                return j + 1
    refuse('unbalanced at %d' % i)


def top_args(text):
    args, i = [], 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text[i] in OPEN_BR:
            j = group_end(text, i)
            args.append(text[i:j])
            i = j
        else:
            j = i
            while j < len(text) and not text[j].isspace() and text[j] not in OPEN_BR:
                j += 1
            args.append(text[i:j])
            i = j
    return args


def block(rel, name, head):
    text = open(os.path.join(BF, rel), encoding='utf-8').read()
    key = 'def %s :=\n' % name
    if text.count(key) != 1:
        refuse('%s: %r found %d times' % (rel, key, text.count(key)))
    a = text.index(key) + len(key)
    body = text[a:text.index('\n\n', a)].split(None, 1)
    if body[0] != head:
        refuse('%s: head %r' % (rel, body[0]))
    args = top_args(body[1])
    named = {}
    pos = []
    for x in args:
        m = re.match(r'^\((\w+) := (.*)\)$', x, re.S)
        if m:
            named[m.group(1)] = m.group(2)
        else:
            pos.append(x)
    return text, pos, named


def main(mode):
    t1, p1, n1 = block('Brownfield/S2B/X86WitDn.lean', 'dn_x86j_value_d4', 'dn_x86j_value')
    t2, p2, n2 = block('Brownfield/S2B/X86WitDnM2.lean', 'dnM2_x86j_value_d4', 'dnM2_x86j_value')
    if len(p1) != 35 or len(p2) != 38 or sorted(n1) != sorted(NAMED) or sorted(n2) != sorted(NAMED):
        refuse('argument counts: v1.1.2 %d positional %r, M2 %d positional %r' % (len(p1), sorted(n1), len(p2), sorted(n2)))
    if p1[:9] != p2[:9] or p1[13:15] != p2[16:18]:
        refuse('the input and store arguments differ in text between the two blocks')
    m2names = set(re.findall(r'^(?:def|theorem) (\w+)', t2, re.M))
    qual = lambda s: re.sub(r'(?<![\w.])(\w+)(?![\w])', lambda m: 'Brownfield.S2BDnM2.' + m.group(1)
                            if m.group(1) in m2names else m.group(1), s)
    lay2 = [qual(x) for x in p2[25:]]
    named = ' '.join('(%s₁ := %s)' % (k, n1[k]) for k in NAMED) + ' ' + ' '.join('(%s₂ := %s)' % (k, qual(n2[k])) for k in NAMED)
    app = 'dn_versions_m2_v112_x86j %s hWDn %s\n    %s\n    %s\n    %s' % (
        ' '.join(p1[:13]), ' '.join(p1[13:22]), ' '.join(p1[22:]), ' '.join(lay2), named)
    run1 = 'WRDnK.atDn (run₂ WRDnK.NDn WRDnK.cfgDn).2 WRDnK.wDn WRDnK.stepsDn WRDnK.evDn'
    run2 = 'WRDnM2K.atDnM2 (run₂ WRDnM2K.NDnM2 WRDnM2K.cfgDnM2).2 WRDnM2K.wDnM2 WRDnM2K.stepsDnM2 WRDnM2K.evDnM2'
    text = '''/-
  STATUS-vir row 882 (%(TAG)s): `dn_versions_m2_v112_x86j` (row 881) WITNESSED at D4's
  contents (base 11 bytes at 0x0C000000, dest 2 cells of 170 at 0x0D000000, `eTyDn 11 4 2` and `eTyDnM2 11 4 2`): its premises
  hold together, at v1.1.2's store and both programs' code, layout and machine. Closed in both source runs (X86WitDnRun,
  X86WitDnM2Run) and taken to both MAIN sides by both walks (X86WitDnMain, X86WitDnM2Main): at D4 the compiled x86-64 code of
  v1.1.2 and of the agent-written fix M2 both reach `done` with words VRel-related to v1.1.2's spec value. Every argument is
  copied from X86WitDn's and X86WitDnM2's D4 blocks; M2's names are its own namespace's twins, read at v1.1.2's constants.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.S2B.X86VersionsDnM2
import Brownfield.S2B.X86WitDnMain
import Brownfield.S2B.X86WitDnM2Main

namespace Brownfield.WVDnM2
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX Brownfield.S2BDn
open Brownfield.BBD Brownfield.BBDM2 Brownfield.WRD
open Brownfield.DNV (msgOf)

/-- Row 880's domain BACK2 at D4's contents, decided by the kernel. -/
theorem hWDn : DNS.dnBack2 (msgOf aBd fBd 11) 11 4 2 = true := by decide +kernel

/-- The x86 version theorem at D4's contents: every premise closed. -/
def dn_versions_m2_v112_x86j_d4 :=
  %(APP)s

/-- **Both main sides at D4**: the x86 runs of v1.1.2's and M2's compiled code each reach `done`, with words VRel-related to
    v1.1.2's spec value. No hypothesis, no resource-exit branch. -/
def dn_versions_m2_v112_x86j_main_d4 :=
  And.intro
    (left_of_noRes (dn_versions_m2_v112_x86j_d4.1 %(RUN1)s)
      (okRun_sound WDnK.okDn))
    (left_of_noRes (dn_versions_m2_v112_x86j_d4.2 %(RUN2)s)
      (okRun_sound WDnM2K.okDnM2))

/-- GROUND (harness/headline_apps.py): the x86 version theorem applied directly at D4, as a library `example`. -/
example :=
  %(APP)s

end Brownfield.WVDnM2

#check @Brownfield.WVDnM2.dn_versions_m2_v112_x86j_main_d4
#print axioms Brownfield.WVDnM2.hWDn
#print axioms Brownfield.WVDnM2.dn_versions_m2_v112_x86j_d4
#print axioms Brownfield.WVDnM2.dn_versions_m2_v112_x86j_main_d4
'''
    if mode == '--probe':
        out = text % dict(TAG='declared probe, NOT of record; GENERATED by tools/mk_dn_versions_m2_x86_wit.py --probe',
                          APP=app, RUN1=run1, RUN2=run2)
        files = [('attempts/DnVersionsX86WitProbe.lean', out)]
    elif mode == '--main':
        lib = text % dict(TAG='GENERATED by tools/mk_dn_versions_m2_x86_wit.py --main, do not edit', APP=app, RUN1=run1, RUN2=run2)
        old = 'theorem hWDn : DNS.dnBack2 (msgOf aBd fBd 11) 11 4 2 = true := by decide +kernel'
        if lib.count(old) != 1 or lib.count('hWDn') != 4:   # the declaration, its two uses, its #print axioms line
            refuse('red anchor: %d, hWDn uses %d' % (lib.count(old), lib.count('hWDn')))
        red = lib.replace(old, old.replace('= true :=', '= false :='))
        red = red.replace('(GENERATED by tools/mk_dn_versions_m2_x86_wit.py --main, do not edit)',
                          "RED (GENERATED by tools/mk_dn_versions_m2_x86_wit.py --main): the domain decision flipped, `= false`", 1)
        files = [('Brownfield/S2B/X86VersionsDnM2Wit.lean', lib), ('attempts/X86VersionsDnM2WitRed.lean', red)]
        lines = red.split('\n')
        print("red: hWDn's decide at (line, Lean's 0-based codepoint column):",
              [(k + 1, l.index('decide')) for k, l in enumerate(lines) if l.startswith('theorem hWDn')])
        print('red: lines applying hWDn (its two uses):',
              [k + 1 for k, l in enumerate(lines) if ' hWDn ' in l and not l.startswith('theorem')])
    else:
        print(__doc__)
        return 2
    for rel, body in files:
        with open(os.path.join(BF, rel), 'x', encoding='utf-8') as f:
            f.write(body)
        print('wrote %s: %d lines' % (rel, body.count('\n')))
    print('M2 layout arguments qualified:', ' '.join(lay2))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else ''))
