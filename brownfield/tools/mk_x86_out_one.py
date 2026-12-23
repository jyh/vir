#!/usr/bin/env python3
"""mk_x86_out_one.py — row 1133 (PREDICTIONS-CARES-COUNT-OUT): the x86 theorems of a program of ONE region, whose Transfer theorem says that the
region is as it was, WITH THAT REGION'S CELLS. tools/mk_x86_out_gen.py refuses such a theorem (it asserts a pre of two regions joined by `∗` and a
post region with its function in parentheses), and its red claims the OLD contents, which here are the new ones. This is its variant for the count
of c-ares 1.11.0 (S2B/X86Kv.lean, S2B/TotalKv.lean):
- the value theorem's text is taken from S2B/X86Kv.lean, the `_total` and `_reaches` texts from S2B/TotalKv.lean; binders unchanged (asserted: the
  text of each twin before its conclusion's done line is the source's but for the theorem's name and its docstring);
- the region is READ from the Transfer theorem's own statement (pre `hP : RegionAt BASE LEN F σ`, post `RegionAt BASE LEN F σq`: the same three
  names, asserted), never typed;
- the done branch gains: for every i < LEN, the CPU's 8-byte word at BASE's cell i is `BitVec.ofInt 64 (F (BASE + i))`;
- the proof is mk_x86_out_gen.py's (G_mem, the Transfer call's value and store halves, `readback_cell`), with `regionAt_cell`, written here, in
  place of `regionAt_right_cell`.
Every edit is asserted to occur once and printed. The red claims F + 1 in the cell; its read-back line and column are printed.
Row 1136 (PREDICTIONS-CARES-COUNT-OUT-CLOSED), with two more paths: a closed call of the `_reaches` twin, its arguments the text of S2B/ClosedKv.lean's
call of the value theorem's `_reaches` as it stands (never typed here), and a red of that call: the same arguments with a layout one word short of
the environment room that the theorem asks, beside one with the room exactly (the layout's other facts assumed, so that only the room can fail).
usage: python3 -I tools/mk_x86_out_one.py BROWNFIELD_DIR OUT_MODULE OUT_RED [OUT_CLOSED OUT_CLOSED_RED]   (outputs opened 'x')"""
import os
import re
import sys

bf, out_m, out_r = sys.argv[1:4]
out_c, out_cr = sys.argv[4:6] if len(sys.argv) >= 6 else (None, None)
assert len(sys.argv) in (4, 6), 'three paths, or five'
S2B = os.path.join(bf, 'Brownfield', 'S2B')
VSRC, TSRC, XSRC = 'X86Kv', 'TotalKv', 'TransferKv'
THM, NEW = 'cares_count_x86_value', 'cares_count_x86_out'
vsrc = open(os.path.join(S2B, VSRC + '.lean'), encoding='utf-8').read()
tsrc = open(os.path.join(S2B, TSRC + '.lean'), encoding='utf-8').read()
xsrc = open(os.path.join(S2B, XSRC + '.lean'), encoding='utf-8').read()


def edit(t, old, new_):
    assert t.count(old) == 1, 'anchor occurs %d times: %r' % (t.count(old), old[:80])
    print('  edit: %r -> %r' % (old[:70], new_[:70]))
    return t.replace(old, new_)


def decl(src, name, end):
    """The docstring and the text of `theorem name`, up to and with the first `end` after it."""
    t0 = src.index('theorem %s ' % name)
    assert src.count('theorem %s ' % name) == 1
    a = src.rfind('/--', 0, t0)
    assert '-/' in src[a:t0] and src[a:t0].count('/--') == 1 and src[a:t0].count('theorem ') == 0
    b = src.index(end, t0) + len(end)
    return src[a:b]


# the region, from the Transfer theorem's own statement
ts = xsrc[xsrc.index('theorem kv_value_typed '):]
ts = ' '.join(ts[:ts.index(':= by')].split())
pre = re.findall(r'\(hP : RegionAt (\w+) (\w+) (\w+) σ\)', ts)
post = re.findall(r'RegionAt (\w+) (\w+) (\w+) σq', ts)
assert len(pre) == 1 and len(post) == 1 and pre == post, (pre, post)
BASE, LEN, F = pre[0]
print('  Transfer theorem kv_value_typed: the region %s of %s cells, contents %s before and after' % (BASE, LEN, F))
CELL = ('∀ i : Nat, i < %s → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay %s) (BitVec.ofNat 64 i)) 8 =\n            ' % (LEN, BASE))
VAL = 'BitVec.ofInt 64 (%s (%s + (i : Int)))' % (F, BASE)
DONE = '(valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK name fn z))) : Atom₂)) ws'

# 1. the value theorem
v = decl(vsrc, THM, '  exact ⟨mm, h⟩\n')
assert '(X86.runP p mm cpu)' in v
m = re.search(r"  rw \[\((kv_value_typed [^\n]*)\)\.1\] at h\n  exact ⟨mm, h⟩\n", v)
assert m and v.count(m.group(0)) == 1, 'the value rewrite was not found exactly once'
call = m.group(1)
print('  captured Transfer call: %s' % call)
v0 = v
v = edit(v, v[:v.index('theorem ')],
         '/-- **%s.** `%s` through G_mem, WITH THE NAME\'S CELLS: at the done state, for every i < %s, the CPU\'s 8-byte word at\n'
         '    %s\'s cell i is the number `%s (%s + i)`, the one that the cell held at the call (the Transfer stage says that the count leaves its region as it\n'
         '    found it). Nothing is said of any other cell. -/\n' % (NEW, THM, LEN, BASE, F, BASE))
v = edit(v, 'theorem %s ' % THM, 'theorem %s ' % NEW)
v = edit(v, DONE + ') ∨', DONE + ' ∧\n          ' + CELL + VAL + ') ∨')
v = edit(v, 'S3.B.G.compile_x86_noovf', 'S3.B.G.compile_x86_mem')
v = edit(v, m.group(0),
         '  obtain ⟨hval, σq, -, hσ\', hQ⟩ :=\n'
         '    ' + call + '\n'
         '  rw [hval] at h\n'
         '  rcases h with ⟨ws, m\', hR, hv, -, hm\', hRR⟩ | hres\n'
         '  · refine ⟨mm, .inl ⟨ws, m\', hR, hv, fun i hi => ?_⟩⟩\n'
         '    obtain ⟨hRq, hHq⟩ := regionAt_cell (σf := σf) hQ hi\n'
         '    rw [← hσ\'] at hRq hHq\n'
         '    exact S3.B.G.readback_cell hR hm\' hRR hlive hRq hi hHq\n'
         '  · exact ⟨mm, .inr hres⟩\n')

# 2. the two theorems of TotalKv
t = decl(tsrc, THM + '_total', 'hD hrip hlive a σ\' w hs hwv⟩\n')
t = edit(t, t[:t.index('theorem ')], '/-- `%s` with the run discharged. -/\n' % NEW)
t = edit(t, 'theorem %s_total ' % THM, 'theorem %s_total ' % NEW)
t = edit(t, DONE + ') ∨', DONE + ' ∧\n          ' + CELL + VAL + ') ∨')
t = edit(t, 'exact ⟨σ\', %s name' % THM, 'exact ⟨σ\', %s name' % NEW)
r = decl(tsrc, THM + '_reaches', 'rfl hEnv hStk)⟩\n')
r = edit(r, r[:r.index('theorem ')],
         '/-- **The compiled count REACHES its answer, and the name is as it was:** the returned value, and each of the name\'s %s cells holding the\n'
         '    number that it held at the call. No run is assumed, and no other way to stop is left. Nothing is said of any other cell. -/\n' % LEN)
r = edit(r, 'theorem %s_reaches ' % THM, 'theorem %s_reaches ' % NEW)
r = edit(r, DONE + ') := by', DONE + ' ∧\n          ' + CELL + VAL + ') := by')
r = edit(r, ':= %s_total name' % THM, ':= %s_total name' % NEW)

# binders unchanged: each twin's text from its first binder to the done line is the source's
for twin, srct, nm in ((v, vsrc, ''), (t, tsrc, '_total'), (r, tsrc, '_reaches')):
    a = twin[twin.index('theorem %s%s ' % (NEW, nm)) + len('theorem %s%s ' % (NEW, nm)):twin.index(DONE)]
    b = srct[srct.index('theorem %s%s ' % (THM, nm)) + len('theorem %s%s ' % (THM, nm)):]
    assert b.startswith(a), nm
    print('  binders of %s%s: %d characters, the source\'s' % (NEW, nm, len(a)))

ns = vsrc.index('namespace Brownfield.S2BX')
opens = vsrc[ns:vsrc.index('\n/--', ns) + 1]
LEMMA = ('/-- **regionAt_cell.** A region, inside a union with a frame: its entry, and its cell b + i. (`S3.B.G.regionAt_right_cell` is this for the right\n'
         '    region of a `∗`.) -/\n'
         'theorem regionAt_cell {b : Int} {Lb : Nat} {fb : Int → Int} {σq σf : Store}\n'
         '    (hP : RegionAt b Lb fb σq) {i : Nat} (hi : i < Lb) :\n'
         '    (σq ⊎ σf).R.lookup b = some Lb ∧ (σq ⊎ σf).H.lookup (b + (i : Int)) = some (fb (b + (i : Int))) := by\n'
         '  have hin : Store.InRegion (b + (i : Int)) b Lb := ⟨by omega, by omega⟩\n'
         '  have hH : σq.H.lookup (b + (i : Int)) = some (fb (b + (i : Int))) := by rw [hP.2, if_pos hin]\n'
         '  have hmH : (b + (i : Int)) ∈ σq.H := Finmap.mem_iff.2 ⟨_, hH⟩\n'
         '  have hmR : b ∈ σq.R := by rw [hP.1, Finmap.mem_singleton]\n'
         '  constructor\n'
         '  · show (σq.R ∪ σf.R).lookup b = some Lb\n'
         '    rw [Finmap.lookup_union_left hmR, hP.1, Finmap.lookup_singleton_eq]\n'
         '  · show (σq.H ∪ σf.H).lookup (b + (i : Int)) = some (fb (b + (i : Int)))\n'
         '    rw [Finmap.lookup_union_left hmH, hH]\n\n')
HEAD = ('/-\n  Row 1133 (PREDICTIONS-CARES-COUNT-OUT): THE COUNT OF c-ares 1.11.0 AT x86 WITH THE NAME\'S CELLS, through G_mem. ON THE PREMISES OF ITS VALUE THEOREM\n'
        '  (the name\'s first NUL inside its cells, `cntK` below 2^31, a layout, a machine at the driver\'s call): where the compiled count ends at a done state, it has its value and each cell of the name holds the number that it held at the call. A run may end at a resource exit instead, of whose cells nothing is said; only `_reaches` leaves that way out, on room in the environment and on the stack.\n'
        '  GENERATED by tools/mk_x86_out_one.py from S2B/%s.lean\'s `%s` and S2B/%s.lean\'s `_total` and `_reaches` (binders unchanged); do not edit.\n'
        '  What it does NOT say: anything of a cell that is not the name\'s (the stack, the environment, the answer\'s cell beyond R3\'s own words).\n'
        '  That the premises can be met together is not said here: S2B/ClosedKvOut.lean (row 1136) applies `_reaches` to closed arguments.\n-/\n'
        'import Brownfield.S2B.%s\nimport Brownfield.S2B.ReadBackT\n\n' % (VSRC, THM, TSRC, TSRC))
PRINTS = ''.join('#print axioms Brownfield.S2BX.%s\n' % n for n in ('regionAt_cell', NEW, NEW + '_total', NEW + '_reaches'))
mod = HEAD + opens + '\n' + LEMMA + v + '\n' + t + '\n' + r + '\nend Brownfield.S2BX\n\n' + PRINTS
open(out_m, 'x', encoding='utf-8').write(mod)
print('wrote %s: %d lines' % (out_m, mod.count('\n')))

# the red: the value twin alone, one cell claimed as another number
modname = os.path.splitext(os.path.basename(out_m))[0]
vr = edit(v, 'theorem %s ' % NEW, 'theorem %sMutF ' % NEW)
vr = edit(vr, VAL + ') ∨', 'BitVec.ofInt 64 (%s (%s + (i : Int)) + 1)) ∨' % (F, BASE))
vr = edit(vr, vr[:vr.index('theorem ')], '/-- The MUTANT: each cell of the name is claimed to hold its number PLUS ONE after the run. -/\n')
red = ('/-\n  RED of row 1133 (PREDICTIONS-CARES-COUNT-OUT): `%s` with the wrong contents claimed. GENERATED by tools/mk_x86_out_one.py; do not edit.\n-/\n'
       'import Brownfield.S2B.%s\n\n' % (NEW, modname)) + opens + '\n' + vr + '\nend Brownfield.S2BX\n'
open(out_r, 'x', encoding='utf-8').write(red)
lines = red.split('\n')
site = [k + 1 for k, l in enumerate(lines) if l.strip().startswith('exact S3.B.G.readback_cell')]
assert len(site) == 1
col = lines[site[0] - 1].index('hHq')
print('wrote %s: %d lines; the read-back line is %d (hHq at 0-based column %d)' % (out_r, len(lines), site[0], col))

# row 1136: the closed call of the `_reaches` twin, and its red
if out_c:
    csrc = open(os.path.join(S2B, 'ClosedKv.lean'), encoding='utf-8').read()
    old = 'closed_call Brownfield.S2BX.%s_reaches as %s_reaches_at from\n' % (THM, THM)
    assert csrc.count(old) == 1
    a = csrc.index(old)
    args = csrc[a + len(old):csrc.index('\n\n', a)]
    pre = csrc[csrc.index('section\n'):a]
    assert pre.count('namespace Brownfield.S2BX\n') == 1 and 'closed_call' not in pre and 'closed_call' not in args
    wit = [l[len('import '):] for l in csrc.split('\n') if l.startswith('import Brownfield.S2B.X86Wit')]
    assert len(wit) == 1, wit
    print('  closed arguments, from S2B/ClosedKv.lean (%d characters, witnesses in %s):' % (len(args), wit[0]))
    print('\n'.join('    ' + l for l in args.split('\n')))
    cmod = os.path.splitext(os.path.basename(out_c))[0]
    am = re.match(r'\s*\w+ \w+ (\d+) (\d+) \w+ ', args)   # the old theorem, the name, z, Ln, fn: the order of the twin's first four binders
    assert am and re.search(r'theorem %s_reaches \(name z : Int\) \(Ln : Nat\) \(fn : Int → Int\)' % NEW, r)
    closed = ('/-\n  GENERATED by tools/mk_x86_out_one.py (row 1136, PREDICTIONS-CARES-COUNT-OUT-CLOSED). Do not edit; regenerate.\n'
              '  The premises of `%s_reaches` (S2B/%s.lean) can be met together: it is applied here to the closed arguments of S2B/ClosedKv.lean\'s call\n'
              '  of `%s_reaches` (that text as it stands: a name of %s cells, its first NUL at cell %s). ONE call; `%s` and `_total` have none of their own.\n-/\n'
              'import Brownfield.ClosedCall\nimport Brownfield.S2B.%s\nimport %s\n\n' % (NEW, modname, THM, am.group(2), am.group(1), NEW, modname, wit[0])
              + pre + 'closed_call Brownfield.S2BX.%s_reaches as %s_reaches_at from\n' % (NEW, NEW) + args
              + '\n\nend Brownfield.S2BX\nend\n\n#print axioms Brownfield.S2BX.%s_reaches_at\n#check @Brownfield.S2BX.%s_reaches_at\n' % (NEW, NEW))
    open(out_c, 'x', encoding='utf-8').write(closed)
    print('wrote %s: %d lines' % (out_c, closed.count('\n')))

    # the red: the environment's room one word short of what the theorem asks, and exactly that
    hs = re.findall(r'\(hEnv : 8 \* (\d+) ≤ Ly\.env0\.toNat - Ly\.envLo\.toNat\)', r)
    assert len(hs) == 1, hs
    need = int(hs[0])
    lay = re.findall(r'\(Ly := (\w+)\)', args)
    assert len(lay) == 1, lay
    ra = args
    for nm in re.findall(r'\b(needMain\w+|needTbl\w+|%s_ok|retc\w+|stub\w+|driverCall_\w+|hlive\w+)\b' % lay[0], args):
        ra = edit(ra, ' ' + nm, ' (by sorry)')
    assert ra.count('(by sorry)') == 7, ra.count('(by sorry)')
    ra = edit(ra, '(Ly := %s)' % lay[0], '(Ly := LAY)')

    def one(nm, layn):
        return 'closed_call Brownfield.S2BX.%s_reaches as %s from\n' % (NEW, nm) + ra.replace('(Ly := LAY)', '(Ly := %s)' % layn) + '\n'
    cred = ('/-\n  RED of row 1136 (PREDICTIONS-CARES-COUNT-OUT-CLOSED): the closed call of `%s_reaches` with %d words of environment room, where the theorem\n'
            '  asks %d, and with %d. The layout\'s other facts are assumed (`sorry`), so that only the room can fail. GENERATED by tools/mk_x86_out_one.py; do not edit.\n-/\n'
            'import Brownfield.S2B.%s\n\n' % (NEW, need - 1, need, need, cmod)
            + pre.replace('section\n', '')
            + '\n/-- %s with %d words of ENV, and with %d. -/\n' % (lay[0], need - 1, need)
            + 'def kvShort : S3.Lay3 := { %s with envLo := %s.env0 - 8 * %d }\n' % (lay[0], lay[0], need - 1)
            + 'def kvEnough : S3.Lay3 := { %s with envLo := %s.env0 - 8 * %d }\n\n' % (lay[0], lay[0], need)
            + '/-! One word short: one error, at hEnv. -/\n' + one('kvo_short', 'kvShort')
            + '\n/-! The room exactly: no error. -/\n' + one('kvo_enough', 'kvEnough')
            + '\n#eval (%s.env0.toNat - %s.envLo.toNat, kvShort.env0.toNat - kvShort.envLo.toNat, kvEnough.env0.toNat - kvEnough.envLo.toNat)\n' % (lay[0], lay[0])
            + 'end Brownfield.S2BX\n')
    open(out_cr, 'x', encoding='utf-8').write(cred)
    cl = cred.split('\n')
    sites = [k + 1 for k, l in enumerate(cl) if l.startswith('closed_call ')]
    assert len(sites) == 2
    print('wrote %s: %d lines; the short call is at line %d, the exact one at line %d; the room asked is %d words' % (out_cr, len(cl), sites[0], sites[1], need))
