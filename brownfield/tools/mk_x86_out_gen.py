#!/usr/bin/env python3
"""mk_x86_out_gen.py — STATUS-vir row 804 (PREDICTIONS-READBACK-T-3): a hardened program's x86 theorem WITH ITS OUTPUT, for
any value theorem proved by ONE value rewrite `rw [(<x>_value_typed …).1] at h; exact ⟨mm, h⟩`. It generalizes
tools/mk_x86_out_writer.py: the output region is READ from the Transfer theorem's own statement, never typed.
- The Transfer call is captured from the value theorem's rewrite line; its theorem is found by name in Brownfield/S2B/*.lean.
- From that theorem's statement: the post's RIGHT region `RegionAt BASE LEN (F)) σq` gives the output, and the pre's
  `hP : (RegionAt … ∗ RegionAt BASE LEN FOLD) σ` gives the old contents FOLD (for the red).
- The value theorem's done branch (its one line ending `ws) ∨`) gains: for every i < LEN, the CPU's 8-byte word at BASE's
  cell i is `BitVec.ofInt 64 (F (BASE + i))`. The proof: G_mem, then the Transfer call's value AND store halves, then the two
  generic read-back lemmas (S2B/ReadBackT.lean).
Every edit is asserted to occur once and printed. The red claims FOLD instead of F; the read-back line's number is printed.
usage: python3 -I tools/mk_x86_out_gen.py BROWNFIELD_DIR SRC THM NEW DESC OUT_MODULE OUT_RED   (outputs opened 'x')"""
import glob
import os
import re
import sys

bf, srcname, thm, new, desc, out_m, out_r = sys.argv[1:8]
src = open(os.path.join(bf, 'Brownfield', 'S2B', srcname + '.lean'), encoding='utf-8').read()
t0 = src.index('theorem %s ' % thm)
a = src.rfind('/--', 0, t0)   # the docstring immediately before the theorem
assert src.count('theorem %s ' % thm) == 1 and '-/' in src[a:t0] and src[a:t0].count('/--') == 1
end_ns = src.find('\nend Brownfield.S2BX', t0)
end_sec = src.find('\nend\n', t0)   # X86GenCSj: each twin closes its own `section`
b = min(x for x in (end_ns, end_sec) if x >= 0)
body = src[a:b + 1]
ns = src.index('namespace Brownfield.S2BX')
sec = src.rfind('\nsection\n', 0, a)
if sec < ns:   # no section: the namespace's opens, as rows 803-804's first programs had them (unchanged output)
    opens = src[ns:src.index('\n/--', ns) + 1]
else:          # inside a `section` (X86GenCSj's _of_gen twins): the namespace line and THAT section's open lines only
    opens = 'namespace Brownfield.S2BX\n' + ''.join(l + '\n' for l in src[sec:a].split('\n') if l.startswith('open '))
    print('  section-local opens: %s' % [l for l in opens.split('\n')[1:] if l])


def edit(t, old, new_):
    assert t.count(old) == 1, 'anchor occurs %d times: %r' % (t.count(old), old[:80])
    print('  edit: %r -> %r' % (old[:70], new_[:70]))
    return t.replace(old, new_)


m = re.search(r"  rw \[\((\w+_value_typed [^\n]*)\)\.1\] at h\n  exact ⟨mm, h⟩\n", body)
assert m and body.count(m.group(0)) == 1, 'the value rewrite was not found exactly once'
call = m.group(1)
tname = call.split()[0]
hits = []
for f in sorted(glob.glob(os.path.join(bf, 'Brownfield', 'S2B', '*.lean'))):
    t = open(f, encoding='utf-8').read()
    if ('theorem %s ' % tname) in t:
        hits.append((f, t))
assert len(hits) == 1, ('Transfer theorem found in %d files' % len(hits), tname)
tf, tt = hits[0]
ts = tt[tt.index('theorem %s ' % tname):]
ts = ts[:ts.index(':= by')]
flat = ' '.join(ts.split())
post = re.findall(r'RegionAt (\w+) (\w+) \((.+?)\)\) σq', flat)
assert len(post) == 1, ('post right regions', post)
BASE, LEN, F = post[0]
pre = re.findall(r'\(hP : \(RegionAt \w+ \w+ \w+ ∗ RegionAt (\w+) (\w+) (\w+)\) σ\)', flat)
assert len(pre) == 1 and pre[0][0] == BASE and pre[0][1] == LEN, ('pre right region', pre)
FOLD = pre[0][2]
print('  captured Transfer call: %s' % call)
# The opens the output contents need (row 804 ADDENDUM 1: bf-776/777 read `put` as unknown; X86Upj never opened it): every
# name a SELECTIVE `open NS (…)` of the Transfer file brings that occurs as a token in F and as no token of the value file's
# opens gets its own `open NS (name)` line, printed. Non-selective opens are never copied.
tok = set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", F))
have = set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", opens))
extra = []
for nsname, names in re.findall(r'^open ([\w.]+) \(([^)]*)\)', tt, re.M):
    for nm in names.split():
        if nm in tok and nm not in have:
            extra.append('open %s (%s)\n' % (nsname, nm))
print('  opens added from the Transfer file: %s' % ([e.strip() for e in extra] or 'none'))
opens = opens.rstrip('\n') + '\n' + ''.join(extra)
print('  Transfer theorem %s in %s: output region %s of %s cells, contents (%s); old contents %s'
      % (tname, os.path.relpath(tf, bf), BASE, LEN, F, FOLD))
dl = [l for l in body.split('\n') if l.endswith('ws) ∨')]
assert len(dl) == 1, ('done-branch lines', dl)
# row 813 (bf-880, P1 FALSE): the program's binder was TYPED as `p`; sum_copy's theorem names it `pr` (its `p` is src's address,
# an Int), so the read-back clause read `X86.runP p` at type ℤ. The name is now READ from the theorem's own run term, asserted unique.
PROG = sorted(set(re.findall(r'\(X86\.runP (\S+) mm cpu\)', body)))
assert len(PROG) == 1, ('program names in the run terms', PROG)
PROG = PROG[0]
print('  the program binder, read from the run term: %s' % PROG)
VAL = 'BitVec.ofInt 64 (%s (%s + (i : Int)))' % ('(' + F + ')', BASE)
DOC = ('/-- **%s.** (%s, carried, through G_mem) WITH THE OUTPUT: for every i < %s, the CPU\'s 8-byte word at %s\'s cell\n'
       '    i is the final store\'s (by the Transfer stage). ' % (new, thm, LEN, BASE))
if body.startswith('/-- **%s.** ' % thm):
    body = edit(body, '/-- **%s.** ' % thm, DOC)
else:   # a docstring without the bold name (X86GenCSj's twins): the new head goes before the old text
    assert body.startswith('/-- ')
    body = DOC + body[len('/-- '):]
    print('  docstring: the new head prepended to the twin\'s own text')
body = edit(body, 'theorem %s ' % thm, 'theorem %s ' % new)
body = edit(body, dl[0], dl[0][:-len('ws) ∨')] + 'ws ∧\n'
            '          ∀ i : Nat, i < %s → (X86.runP %s mm cpu).mem.readN (cellAddr (scaleLay %s) (BitVec.ofNat 64 i)) 8 =\n'
            '            %s) ∨' % (LEN, PROG, BASE, VAL))
body = edit(body, 'S3.B.G.compile_x86_noovf', 'S3.B.G.compile_x86_mem')
body = edit(body, m.group(0),
            '  obtain ⟨hval, σq, -, hσ\', hQ⟩ :=\n'
            '    ' + call + '\n'
            '  rw [hval] at h\n'
            '  rcases h with ⟨ws, m\', hR, hv, -, hm\', hRR⟩ | hres\n'
            '  · refine ⟨mm, .inl ⟨ws, m\', hR, hv, fun i hi => ?_⟩⟩\n'
            '    obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) hQ hi\n'
            '    rw [← hσ\'] at hRq hHq\n'
            '    exact S3.B.G.readback_cell hR hm\' hRR hlive hRq hi hHq\n'
            '  · exact ⟨mm, .inr hres⟩\n')
HEAD = ('/-\n  STATUS-vir row 804 (PREDICTIONS-READBACK-T-3): %s at x86 WITH ITS OUTPUT, through G_mem.\n'
        '  GENERATED by tools/mk_x86_out_gen.py from S2B/%s.lean\'s `%s` (binders unchanged); do not edit.\n-/\n'
        'import Brownfield.S2B.%s\nimport Brownfield.S2B.ReadBackT\n\n' % (desc, srcname, thm, srcname))
mod = HEAD + opens + '\n' + body + 'end Brownfield.S2BX\n\n#print axioms Brownfield.S2BX.%s\n' % new
open(out_m, 'x', encoding='utf-8').write(mod)
print('wrote %s: %d lines' % (out_m, mod.count('\n')))
modname = os.path.splitext(os.path.basename(out_m))[0]
red = mod.replace('/-\n  STATUS-vir row 804 (PREDICTIONS-READBACK-T-3):', '/-\n  RED of row 804 (the OLD contents claimed):', 1)
for old, new_ in [('import Brownfield.S2B.%s\nimport Brownfield.S2B.ReadBackT\n' % srcname, 'import Brownfield.S2B.%s\n' % modname),
                  ('theorem %s ' % new, 'theorem %sMutF ' % new),
                  ('            %s) ∨' % VAL, '            BitVec.ofInt 64 (%s (%s + (i : Int)))) ∨' % (FOLD, BASE)),
                  ('#print axioms Brownfield.S2BX.%s\n' % new, '')]:
    assert red.count(old) == 1, old[:60]
    red = red.replace(old, new_)
open(out_r, 'x', encoding='utf-8').write(red)
lines = red.split('\n')
site = [k + 1 for k, l in enumerate(lines) if l.strip().startswith('exact S3.B.G.readback_cell')]
assert len(site) == 1
col = lines[site[0] - 1].index('hHq')
print('wrote %s: %d lines; the read-back line is %d (hHq at 0-based column %d)' % (out_r, len(lines), site[0], col))
