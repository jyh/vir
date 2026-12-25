"""STATUS-vir row 735 stage 4c (PREDICTIONS-HARDENED-KJ-5): generate S2B/X86MainKj.lean, the hardened count's MAIN side at "a",
from X86MainZj.lean (row 734's) by ORDERED renames (each prints the tokens it touches) and the hand edits below (each anchor must
occur exactly once), plus ONE added measurement: the PLAIN count's word-run stop index from the same start state (TypedKv's term),
printed beside the hardened one, so the poison statements' cost is read, not inferred. No size name survives (asserted).
usage: python3 -I tools/mk_cares_count_main_kj.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/X86MainKj.lean opened 'x')"""
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
RENAMES = [('cares_size_x86j_mainZ', 'cares_count_x86j_mainK'), ('cares_size_x86j_closedZ', 'cares_count_x86j_closedK'),
           ('X86WitZj', 'X86WitKj'), ('Γzj', 'Γkj'), ('eTyJ', 'eTyKj'), ('s0Zj', 's0Kj'), ('okZj', 'okKj')]
STALE = ['cares_size', 'Zj', 'eTyJ', 'Γzj']

def edit(text, old, new):
    n = text.count(old)
    assert n == 1, f'edit anchor occurs {n} times: {old[:80]!r}'
    return text.replace(old, new)

t = open(os.path.join(src_dir, 'Brownfield/S2B/X86MainZj.lean')).read()
t = t[t.index('-/\n') + 3:]          # the header is rewritten below
for old, new in RENAMES:
    toks = sorted({x for x in TOK.findall(t) if old in x})
    print(f'  rename {old!r} -> {new!r}: {t.count(old)} in {toks}')
    t = t.replace(old, new)
for s in STALE:
    left = sorted({x for x in TOK.findall(t) if s in x})
    assert not left, (s, left)
t = edit(t, 'import Brownfield.S2B.WRunOk\n', 'import Brownfield.S2B.WRunOk\nimport Brownfield.S2B.TypedKv\n')
t = edit(t, '/-- G\'s start state for the hardened instance at "a". -/', '/-- G\'s start state for the hardened count at "a". -/')
t = edit(t, """/-- **cares_count_x86j_mainK.** At "a" the hardened compiled size function's x86 run is R3-related to a word run that ends `done`
    with a word VRel-related to z + 2 = 3. No hypothesis, no resource disjunct. -/""",
         """/-- **cares_count_x86j_mainK.** At "a" the hardened compiled count's x86 run is R3-related to a word run that ends `done` with
    a word VRel-related to cntK = 3. No hypothesis, no resource disjunct. -/""")
t = edit(t, '#check @Brownfield.S2BX.cares_count_x86j_mainK\n', """-- the PLAIN count's stop index from the same start state (TypedKv's term), for the poison statements' cost
open Brownfield.S2BX Brownfield.S2BS Brownfield.WRD VIRC VIRL1 VIRL2 Brownfield.LoaderB in
#eval (List.range 1001).find? (fun j => (stepW (lower2T Γk eTyK []).2 (runWS (lower2T Γk eTyK []).2 j
  (.run (lower2T Γk eTyK []).1 [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty)))).isNone)

#check @Brownfield.S2BX.cares_count_x86j_mainK
""")
header = """/-
  STATUS-vir row 735 stage 4c (PREDICTIONS-HARDENED-KJ-5): the HARDENED count (T's `--poison-join` term, c-ares 1.11.0) on its MAIN
  side at the name "a": the word run of its table from G's start state stops, and no state on the way has a reason to return RES
  at `layZ` (WRunOk's linear walk, kernel `decide`; fuel 1000 is a bound, not the stop index), so `left_of_noRes` drops the
  resource disjunct of `cares_count_x86j_closedK`. The statement of `cares_count_x86j_mainK` is INFERRED, never typed. GENERATED
  by tools/mk_cares_count_main_kj.py from X86MainZj.lean; the plain count's stop index is printed beside the hardened one.
-/
"""
t = header + t
open(os.path.join(out_dir, 'X86MainKj.lean'), 'x').write(t)
print('written; lines', t.count('\n'))
