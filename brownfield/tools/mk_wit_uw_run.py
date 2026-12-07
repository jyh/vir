"""Row 830 step R: promote attempts/WitUwRunProbe.lean (green at bf-933) to Brownfield/S2B/X86WitUwRun.lean, and derive the red
attempts/X86WitUwRunRed.lean: X86WitUwRun with ONE change, the run's fuel 900 -> 1 (false, and small: one step, so the kernel
fails cleanly; a heavy false decide aborts instead, card big-decide-split). The GENERIC section (retAtom, endB, of_endB) is
X86WitW4Run's, imported and not copied, so its red is row 807's and is not repeated here.
Asserted edits: each old text occurs exactly once. Outputs are opened 'x'. The red position is FOUND in the generated text.
usage: python3 -I tools/mk_wit_uw_run.py <brownfield dir>"""
import sys, os, difflib

root = sys.argv[1]
src = open(os.path.join(root, 'attempts/WitUwRunProbe.lean'), encoding='utf-8').read()


def edit(text, old, new):
    n = text.count(old)
    assert n == 1, (old[:60], n)
    return text.replace(old, new)


lib = edit(src, "(declared probe, NOT of record)", "(copied from attempts/WitUwRunProbe.lean, green at bf-933)")
red = edit(lib, "def NUw : Nat := 900\n", "def NUw : Nat := 1\n")
red = edit(red, "(copied from attempts/WitUwRunProbe.lean, green at bf-933)",
           "RED: X86WitUwRun with ONE change, the run's fuel 900 -> 1 (false, and small)")

for path, text in (('Brownfield/S2B/X86WitUwRun.lean', lib), ('attempts/X86WitUwRunRed.lean', red)):
    with open(os.path.join(root, path), 'x', encoding='utf-8') as f:
        f.write(text)

for name, text, base in (('lib', lib, src), ('red', red, lib)):
    d = [l for l in difflib.unified_diff(base.splitlines(), text.splitlines(), lineterm='', n=0)
         if l.startswith(('+', '-')) and not l.startswith(('+++', '---'))]
    print(name, 'changed lines vs', 'probe' if name == 'lib' else 'lib', '=', len(d) // 2, '; lines', len(text.splitlines()))
    for l in d:
        print('  ', l[:140])

lines = red.splitlines()
pos = [(i + 1, l.index('decide')) for i, l in enumerate(lines) if l.startswith('theorem endUw ')]
assert len(pos) == 1, pos
print('red endUw decide line/col:', pos)
