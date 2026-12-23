"""Row 830 step B: promote attempts/WitUwProbe.lean (green at bf-929) to Brownfield/S2B/X86WitUw.lean, and derive two reds from
it, each ONE code line changed (and the header). tools/mk_wit_w4.py's form, re-aimed at the W twin's four-region witness.
Asserted edits: every replaced text must occur exactly once. Output files are opened 'x' (never overwrite).
The red positions are FOUND in the generated text and printed; the pin quotes this printout.
usage: python3 -I tools/mk_wit_uw.py <brownfield dir>"""
import sys, os, difflib

root = sys.argv[1]
src = open(os.path.join(root, 'attempts/WitUwProbe.lean'), encoding='utf-8').read()


def edit(text, old, new):
    n = text.count(old)
    assert n == 1, (old, n)
    return text.replace(old, new)


lib = edit(src, "(declared probe, NOT of record)", "(copied from attempts/WitUwProbe.lean, green at bf-929)")
red_l = edit(lib, "  env0 := 0x1000FFC0\n", "  env0 := 0x1000FFC8\n")
red_l = edit(red_l, "(copied from attempts/WitUwProbe.lean, green at bf-929)",
             "RED L (the layout's): X86WitUw with ONE change, env0 one word higher, so the eight words end past envTop")
red_s = edit(lib, "def LcUw : Nat := 4\n", "def LcUw : Nat := 3\n")
red_s = edit(red_s, "(copied from attempts/WitUwProbe.lean, green at bf-929)",
             "RED S (the store's): X86WitUw with ONE change, the heap region one cell short of sizeW 1 1 [1, 2] = 4")

outs = [('Brownfield/S2B/X86WitUw.lean', lib), ('attempts/X86WitUwRedL.lean', red_l), ('attempts/X86WitUwRedS.lean', red_s)]
for path, text in outs:
    with open(os.path.join(root, path), 'x', encoding='utf-8') as f:
        f.write(text)

for name, text in (('lib', lib), ('redL', red_l), ('redS', red_s)):
    base = src if name == 'lib' else lib
    d = [l for l in difflib.unified_diff(base.splitlines(), text.splitlines(), lineterm='', n=0)
         if l.startswith(('+', '-')) and not l.startswith(('+++', '---'))]
    print(name, 'changed lines vs', 'probe' if name == 'lib' else 'lib', '=', len(d) // 2, '; lines', len(text.splitlines()))
    for l in d:
        print('  ', l[:140])

# RED L: driverCallUw's `hi := by decide` (the eight words against envTop); the error sits at `decide`.
lines = red_l.splitlines()
hl = [(i + 1, l.index('decide')) for i, l in enumerate(lines) if l.strip() == 'hi := by decide']
assert len(hl) == 1, hl
print('redL hi line/col:', hl)

# RED S: the `hLc` argument of each of the FOUR applications. Its line is the one that opens with hNlt's and hLc's
# `(by decide)` and then names the store; hLc is the SECOND `(by decide)` there; the error sits at its `decide`.
lines = red_s.splitlines()
needle = '    (by decide) (by decide) σw Store.empty hPUw'
hs = []
for i, l in enumerate(lines):
    if l.startswith(needle):
        first = l.index('(by decide)')
        second = l.index('(by decide)', first + 1)
        hs.append((i + 1, second + len('(by ')))
assert len(hs) == 4, hs
print('redS hLc lines/cols:', hs)
