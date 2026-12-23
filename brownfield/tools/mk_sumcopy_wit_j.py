#!/usr/bin/env python3
"""mk_sumcopy_wit_j.py — STATUS-vir row 744 (PREDICTIONS-HARDENED-GS-1): from the hand-written plain witness
Brownfield/S2B/X86WitSf.lean, GENERATE
  * Brownfield/S2B/X86WitSfj.lean: the HARDENED twin — X86WitSf's W4..W6 sections (from the line `/-! ### W4` to
    `end Brownfield.S2BX`) under the token renames in RENAMES, in namespace Brownfield.S2BXJ with `open Brownfield.S2BX`
    (a seat card), and the tail lines that name a renamed declaration, requalified;
  * attempts/X86WitSfMutW.lean: red 1, X86WitSf with ONE change, the buffer's length argument word written as 15;
  * attempts/X86WitSfjMutF.lean: red 2, X86WitSfj with ONE change, the no-RES walk's fuel 2000 -> 10;
and print each red's predicted site (line:column of the `decide` that must fail; column = codepoints before it, Lean's form).
usage: python3 -I tools/mk_sumcopy_wit_j.py [--dry DIR] [--check] [--site-control]   (run from brownfield/)
  --dry DIR       write the three outputs under DIR (same relative paths), never into the tree
  --check         byte-compare the tree's three files against a fresh generation (rc 1 on any difference)
  --site-control  run the site finder on row 740's confirmed red (attempts/X86WitEjPMutF.lean, :29:74) and exit
Refusals (rc 2): a RENAMES key absent from the section; a declaration in the section that RENAMES does not rename; a section
marker missing; a mutant's needle not found exactly once. Renames are token-bounded: no identifier character (Python's \\w,
which includes Unicode letters and subscripts, or ') on either side; a preceding `.` is allowed, so a qualified name is renamed.
LIMITS: text renames, not elaboration; whether the outputs build is the build's question (GS2), not this tool's."""
import os
import re
import sys

SRC = 'Brownfield/S2B/X86WitSf.lean'
OUT_J = 'Brownfield/S2B/X86WitSfj.lean'
OUT_MW = 'attempts/X86WitSfMutW.lean'
OUT_MF = 'attempts/X86WitSfjMutF.lean'

# Longest names first is not needed (token boundaries), but the order is fixed so the output is deterministic.
RENAMES = [
    ('sumcopy_x86_closedSc', 'sumcopy_x86j_closedSc'),
    ('sumcopy_x86_mainSc', 'sumcopy_x86j_mainSc'),
    ('sumcopy_x86', 'sumcopy_x86j'),
    ('Γf', 'Γsfj'),
    ('eTyF', 'eTySfj'),
    ('CSc', 'CScj'),
    ('PSc', 'PScj'),
    ('bytesSc_lt', 'bytesScj_lt'),
    ('hbytesSc', 'hbytesScj'),
    ('needMainSc', 'needMainScj'),
    ('needTblSc', 'needTblScj'),
    ('stubSc', 'stubScj'),
    ('hcanonSc', 'hcanonScj'),
    ('cSc', 'cScj'),
    ('NSc', 'NScj'),
    ('aSc', 'aScj'),
    ('wSc', 'wScj'),
    ('rSc_eq', 'rScj_eq'),
    ('stepsSc', 'stepsScj'),
    ('evSc', 'evScj'),
    ('s0Sc', 's0Scj'),
    ('okSc', 'okScj'),
]

MUT_W = ('(laySc.env0 + 8) (BitVec.ofNat 64 16) 8', '(laySc.env0 + 8) (BitVec.ofNat 64 15) 8')
MUT_F = ('2000 s0Scj', '10 s0Scj')

HEADER_J = '''/-
  [row 744, PREDICTIONS-HARDENED-GS-1: GENERATED from X86WitSf.lean's W4-W6 by tools/mk_sumcopy_wit_j.py; token renames only]
  A CLOSED witness of the HARDENED `sumcopy_x86j` (row 743: the plain statement with the names mapped) at X86WitSf's input
  (n = 2, the src "a", the 16-cell zero buffer). Reused from X86WitSf (imported): the store σSc, laySc, cpuSc, driverCall_sc,
  hliveSc, retcSc and the source facts. Re-derived here for eTySfj 2: the code facts, the source run, the closed application,
  the no-RES walk and the main side.
-/
import Brownfield.S2B.X86WitSf
import Brownfield.S2B.X86Sfj

namespace Brownfield.S2BXJ
'''


def die(msg):
    print('mk_sumcopy_wit_j: REFUSED: ' + msg, file=sys.stderr)
    sys.exit(2)


def tok_re(t):
    return re.compile(r"(?<![\w'])" + re.escape(t) + r"(?![\w'])")


def rename(text):
    for old, new in RENAMES:
        text = tok_re(old).sub(new, text)
    return text


def gen_j(src):
    lines = src.split('\n')
    try:
        i0 = next(i for i, l in enumerate(lines) if l.startswith('/-! ### W4'))
        i1 = next(i for i, l in enumerate(lines) if l == 'end Brownfield.S2BX')
        io = next(i for i, l in enumerate(lines) if l.startswith('open VIRC '))
    except StopIteration:
        die('a section marker (/-! ### W4, end Brownfield.S2BX, open VIRC) is missing in ' + SRC)
    sec = '\n'.join(lines[i0:i1])
    for old, _ in RENAMES:
        if not tok_re(old).search(sec):
            die('RENAMES key %r does not occur in the W4-W6 section (a stale table)' % old)
    keys = {o for o, _ in RENAMES}
    for m in re.finditer(r'^(?:theorem|def) (\S+)', sec, re.M):
        if m.group(1) not in keys:
            die('declaration %r in the W4-W6 section is not renamed by RENAMES' % m.group(1))
    tail = []
    for l in lines[i1 + 1:]:
        m = re.match(r'#(?:check @|print axioms )Brownfield\.S2BX\.(\S+)$', l)
        if m and m.group(1) in keys:
            tail.append(rename(l.replace('Brownfield.S2BX.', 'Brownfield.S2BXJ.')))
    out = HEADER_J + lines[io] + '\nopen Brownfield.S2BX\n\n' + rename(sec) + '\nend Brownfield.S2BXJ\n\n' + '\n'.join(tail) + '\n'
    return out


def mutate(text, needle, repl, what):
    n = text.count(needle)
    if n != 1:
        die('%s: the needle %r occurs %d times (exactly 1 required)' % (what, needle, n))
    return text.replace(needle, repl)


def site(text, line_pred, what):
    """The line:col (1-based line, 0-based codepoint column) of the `decide` on the first line satisfying line_pred."""
    for i, l in enumerate(text.split('\n')):
        if line_pred(l):
            c = l.find('decide')
            if c < 0:
                die('%s: the site line has no decide' % what)
            return '%d:%d' % (i + 1, c)
    die('%s: no site line' % what)


def main(argv):
    if argv[:1] == ['--site-control']:
        t = open('attempts/X86WitEjPMutF.lean', encoding='utf-8').read()
        s = site(t, lambda l: l.startswith('theorem okWjE '), 'control')
        print('site control: X86WitEjPMutF okWjE decide at :%s (row 740 confirmed :29:74) -> %s' % (s, 'MATCH' if s == '29:74' else 'DIFFER'))
        return 0 if s == '29:74' else 1
    dry = None
    if '--dry' in argv:
        dry = argv[argv.index('--dry') + 1]
    src = open(SRC, encoding='utf-8').read()
    j = gen_j(src)
    mw = '-- MUTANT (row 744, GS4 red 1): X86WitSf with the buffer length argument word written as 15\n' + \
        mutate(src, MUT_W[0], MUT_W[1], 'MutW')
    mf = '-- MUTANT (row 744, GS4 red 2): X86WitSfj with the no-RES walk fuel 2000 -> 10\n' + \
        mutate(j, MUT_F[0], MUT_F[1], 'MutF')
    outs = {OUT_J: j, OUT_MW: mw, OUT_MF: mf}
    # red 1: the `words` arm j = 1 (the length word at env0 + 8); red 2: okScj's walk.
    print('red 1 site (attempts/X86WitSfMutW.lean, driverCall_sc words arm j = 1):',
          site(mw, lambda l: l.strip().startswith('| 1, _ =>'), 'MutW'))
    print('red 2 site (attempts/X86WitSfjMutF.lean, okScj):', site(mf, lambda l: l.startswith('theorem okScj '), 'MutF'))
    if '--check' in argv:
        bad = 0
        for p, t in outs.items():
            cur = open(p, encoding='utf-8').read() if os.path.exists(p) else None
            ok = cur == t
            bad += not ok
            print('check %s: %s' % (p, 'EQUAL' if ok else 'DIFFER'))
        return 1 if bad else 0
    for p, t in outs.items():
        dest = os.path.join(dry, p) if dry else p
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        with open(dest, 'x' if not dry else 'w', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines, %d B)' % (dest, t.count('\n'), len(t.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
