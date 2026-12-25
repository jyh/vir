"""Row 807 (c): promote attempts/WholeRunW4Kernel.lean (green at bf-864) to Brownfield/S2B/X86WitW4Run.lean, and derive the red
attempts/X86WitW4RunRed.lean: the file's GENERIC section alone (retAtom, endB, of_endB) with ONE change, of_endB's `none` branch
without its `cases h`, so that goal is left open. The red holds no run, so it costs no kernel evaluation of the whole (bf-864's
peak was 22 GB). A false heavy `decide +kernel` aborts instead of failing cleanly (card big-decide-split), so the heavy fact
gets no red. Asserted edits: each old text occurs exactly once. Outputs are opened 'x'.
usage: python3 -I tools/mk_wit_w4_run.py <brownfield dir>"""
import sys, os

root = sys.argv[1]
src = open(os.path.join(root, 'attempts/WholeRunW4Kernel.lean'), encoding='utf-8').read()


def edit(text, old, new):
    n = text.count(old)
    assert n == 1, (old[:60], n)
    return text.replace(old, new)


lib = edit(src, "(declared probe, NOT of record)", "(copied from attempts/WholeRunW4Kernel.lean, green at bf-864)")

# the red: header, imports and namespace line, then the generic section only, then `end`
head_end = lib.index("/-! ### GENERIC")
gen_end = lib.index("/-! ### The run at σ4 -/")
red = lib[:head_end] + lib[head_end:gen_end] + "end Brownfield.WR4K\n\n#print axioms Brownfield.WR4K.of_endB\n"
red = edit(red, "(copied from attempts/WholeRunW4Kernel.lean, green at bf-864)",
           "RED: X86WitW4Run's GENERIC section alone, ONE change (of_endB's `none` branch without `cases h`)")
red = edit(red, "    | none => rw [hv] at h; cases h\n", "    | none => rw [hv] at h\n")

for path, text in (('Brownfield/S2B/X86WitW4Run.lean', lib), ('attempts/X86WitW4RunRed.lean', red)):
    with open(os.path.join(root, path), 'x', encoding='utf-8') as f:
        f.write(text)

lines = red.splitlines()
print('lib lines', lib.count('\n'), 'red lines', red.count('\n'))
print('red mutated line:', [i + 1 for i, l in enumerate(lines) if l == '    | none => rw [hv] at h'])
print('red of_endB line:', [i + 1 for i, l in enumerate(lines) if l.startswith('theorem of_endB')])
