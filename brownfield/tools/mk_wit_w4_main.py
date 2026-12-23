"""Row 811: promote attempts/WholeWalkW4Kernel.lean (green at bf-871) to Brownfield/S2B/X86WitW4Main.lean, and derive the red
attempts/X86WitW4MainRed.lean: the same file with ONE change, the walk's fuel 2000 → 1. That decision is FALSE and SMALL (one
ResWhy test and one word step), so it fails cleanly. A false decision at the full fuel would be heavy, and a heavy false
`decide +kernel` aborts (card big-decide-split). Asserted edits; outputs opened 'x'. Prints the red's error position, found by text.
usage: python3 -I tools/mk_wit_w4_main.py <brownfield dir>"""
import sys, os

root = sys.argv[1]
src = open(os.path.join(root, 'attempts/WholeWalkW4Kernel.lean'), encoding='utf-8').read()


def edit(text, old, new):
    n = text.count(old)
    assert n == 1, (old[:60], n)
    return text.replace(old, new)


lib = edit(src, "(declared probe, NOT of record)", "(copied from attempts/WholeWalkW4Kernel.lean, green at bf-871)")
red = edit(lib, "(copied from attempts/WholeWalkW4Kernel.lean, green at bf-871)",
           "RED: X86WitW4Main with ONE change, the walk's fuel 2000 -> 1 (false, and small)")
red = edit(red, "[]).2 2000 s0W4 = true := by decide +kernel", "[]).2 1 s0W4 = true := by decide +kernel")
for path, text in (('Brownfield/S2B/X86WitW4Main.lean', lib), ('attempts/X86WitW4MainRed.lean', red)):
    with open(os.path.join(root, path), 'x', encoding='utf-8') as f:
        f.write(text)
lines = red.splitlines()
pos = [(i + 1, l.index('decide')) for i, l in enumerate(lines) if '1 s0W4 = true := by decide +kernel' in l]
print('lib lines', lib.count(chr(10)), 'red lines', red.count(chr(10)), 'red decide at', pos)
