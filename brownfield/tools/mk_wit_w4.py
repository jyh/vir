"""Row 807 (b): promote attempts/WitW4Probe.lean (green at bf-859) to Brownfield/S2B/X86WitW4.lean, and derive two reds from it,
each ONE line changed. Asserted edits: every replaced text must occur exactly once. Output files are opened 'x' (never overwrite).
usage: python3 -I tools/mk_wit_w4.py <brownfield dir>"""
import sys, os, difflib

root = sys.argv[1]
src = open(os.path.join(root, 'attempts/WitW4Probe.lean'), encoding='utf-8').read()


def edit(text, old, new):
    n = text.count(old)
    assert n == 1, (old, n)
    return text.replace(old, new)


lib = edit(src, "(declared probe, NOT of record)", "(copied from attempts/WitW4Probe.lean, green at bf-859)")
red_l = edit(lib, "  env0 := 0x1000FFC0\n", "  env0 := 0x1000FFC8\n")
red_l = edit(red_l, "(copied from attempts/WitW4Probe.lean, green at bf-859)",
             "RED L (the layout's): X86WitW4 with ONE change, env0 one word higher, so the eight words end past envTop")
red_s = edit(lib, "def Lc4 : Nat := 19\n", "def Lc4 : Nat := 18\n")
red_s = edit(red_s, "(copied from attempts/WitW4Probe.lean, green at bf-859)",
             "RED S (the store's): X86WitW4 with ONE change, the heap region one cell short of z + 18")

outs = [('Brownfield/S2B/X86WitW4.lean', lib), ('attempts/X86WitW4RedL.lean', red_l), ('attempts/X86WitW4RedS.lean', red_s)]
for path, text in outs:
    with open(os.path.join(root, path), 'x', encoding='utf-8') as f:
        f.write(text)

for name, text in (('lib', lib), ('redL', red_l), ('redS', red_s)):
    base = src if name == 'lib' else lib
    d = [l for l in difflib.unified_diff(base.splitlines(), text.splitlines(), lineterm='', n=0)
         if l.startswith(('+', '-')) and not l.startswith(('+++', '---'))]
    print(name, 'changed lines vs', 'probe' if name == 'lib' else 'lib', '=', len(d) // 2)
    for l in d:
        print('  ', l[:140])
lines = red_l.splitlines()
print('redL hi line/col:', [(i + 1, l.index('decide')) for i, l in enumerate(lines) if l.strip() == 'hi := by decide'])
lines = red_s.splitlines()
print('redS hLc lines/cols:', [(i + 1, l.index('(by decide)') + 4) for i, l in enumerate(lines) if 'hzeroZ hnzZ hbyteZ (by decide)' in l])
