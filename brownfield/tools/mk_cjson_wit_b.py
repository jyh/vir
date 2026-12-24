#!/usr/bin/env python3
"""mk_cjson_wit_b.py: row 1053, the witness, stage B: generate S2B/X86WitCjB.lean, CLOSED calls of cJSON_Minify's x86 theorems
at a text that the function SHORTENS, " a" (the bytes 32 and 97, and the NUL: three cells), in a store, a layout and a machine
of its own. Stage A (mk_cjson_wit.py, the text "a") leaves the buffer as it was; here the SPEC's buffer after is 97, 0, 0.

usage: python3 -I -B tools/mk_cjson_wit_b.py BROWNFIELD_DIR OUT_DIR      (OUT_DIR/X86WitCjB.lean is opened 'x')

The text is ONE constant here (S). What follows from it is COMPUTED, never typed: the kept bytes and the buffer after, by a
mirror of CjsonSpec.lean's `mini` and `region` that must first give the right side of every `example` of that file (16,
counted); the store's cells; the machine's cell writes (the nonzero cells); the case split; the lists in the statements. The
numbers that the PROSE below names are asserted against the computed ones.
What is SPLICED, never typed here (each anchor must occur exactly the stated number of times, each rename prints its tokens):
  - `updW`, `setW`, `region_setW`, from S2B/X86WitUw.lean, names kept, into the namespace Brownfield.S2BX.CjB (that file is
    not imported: its imports are another program's);
  - the layout and its `_vals`, from S2B/X86WitZv.lean (two argument words); it must equal X86WitDn's with env0 moved;
  - from S2B/X86WitDn.lean, under ordered renames: the store's facts over the empty frame, three one-region fragments
    (`wf_region …`, `placed_region …`, `cells_region …`), the range lemma, the live cells' lemma (its two-region case split
    replaced by `region_inv`), the 18 fields of the layout's proof (they must equal X86WitZv's `layZ_ok` but for the live
    cells' lemma), the driver's three words, one cell write, two argument words, the registers, the read-back lemma, the
    driver call's fields (two word cases in place of four);
  - from S2B/X86WitCj.lean (stage A): the forms of the text's facts and of the region in the claim's words, the statements
    of the four facts that name the layout (restated of this one; their proofs are FACT_PROOFS below), and the calls' argument list,
    which must equal ARGS_X86 + ROOM below under the renames;
  - the stated form of the out theorem, from S2B/TotalCj.lean's `cjson_minify_x86_out_reaches`, with five replacements; the
    machine's words at the start (`startCjB`) are stated in the same clause, with the memory and the list replaced.
What is NEW text, held below: the header, the docstrings, the store's three definitions (X86WitDn's form: a zero fill and
one cell set per nonzero byte; its innermost forms are asserted to stand there), and the calls. The argument list of the
calls is ONE string, used by every call.
No name of the source files' programs survives in the body (asserted). Refuses (an assertion) on any anchor count that differs.
LIMITS: it elaborates nothing; it has no compare mode (the file's custody is its build log); it does not write a results page.
The mirror of `mini` is read against 16 examples, none of them this text; Lean's own `decide` on `miniCjB` is the judge."""
import os
import re
import sys

TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")

S = [32, 97]            # the text: a space, then "a"
N_EXAMPLES = 16         # CjsonSpec.lean's `example` lines, each the C's own output


def edit(text, old, new, count=1):
    n = text.count(old)
    assert n == count, f'edit anchor occurs {n} times (expected {count}): {old[:90]!r}'
    return text.replace(old, new)


def rename(text, renames, label):
    for old, new in renames:
        toks = sorted({x for x in TOK.findall(text) if old in x}) if ' ' not in old else []
        print(f'  {label}: rename {old!r} -> {new!r}: {text.count(old)} in {toks}')
        assert text.count(old) > 0, f'{label}: nothing to rename for {old!r}'
        text = text.replace(old, new)
    return text


def between(text, start, end, label):
    assert text.count(start) == 1, f'{label}: start anchor occurs {text.count(start)} times'
    i = text.index(start)
    assert text.count(end, i) == 1, f'{label}: end anchor occurs {text.count(end, i)} times after the start'
    return text[i:text.index(end, i)]


def once(text, s, label):
    assert text.count(s) == 1, f'{label}: anchor occurs {text.count(s)} times: {s[:90]!r}'
    return s


def stale(text, words, label):
    for s in words:
        left = sorted({x for x in TOK.findall(text) if s in x})
        assert not left, (label, s, left)


def mini(s, md='top'):
    """CjsonSpec.lean's `mini`, case for case; None where it gives `none`."""
    if not s:
        return [] if md in ('top', 'line') else None
    c, t = s[0], s[1:]
    nxt = t[0] if t else None

    def keep(m):
        r = mini(t, m)
        return None if r is None else [c] + r
    if md == 'top':
        if c in (32, 9, 13, 10):
            return mini(t, 'top')
        if c == 47 and nxt == 47:
            return mini(t, 'line')
        if c == 47 and nxt == 42:
            return mini(t, 'block')
        return keep('str') if c == 34 else keep('top')
    if md == 'line':
        return mini(t, 'top') if c == 10 else mini(t, 'line')
    if md == 'block':
        return mini(t, 'close') if (c == 42 and nxt == 47) else mini(t, 'block')
    if md == 'close':
        return mini(t, 'top')
    if md == 'str':
        return keep('top') if c == 34 else keep('esc') if c == 92 else keep('str')
    assert md == 'esc', md
    return keep('str')


def region(s, out):
    """CjsonSpec.lean's `region`: out ++ 0 :: (s ++ [0]).drop (out.length + 1)."""
    return out + [0] + (s + [0])[len(out) + 1:]


def lst(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def spec(src_dir):
    """The mirror against every `example` of CjsonSpec.lean; then the kept bytes and the buffer after, for S."""
    t = open(os.path.join(src_dir, 'Brownfield', 'CjsonSpec.lean'), encoding='utf-8').read()
    once(t, 'def region (s out : List Nat) : List Nat := out ++ 0 :: (s ++ [0]).drop (out.length + 1)\n', 'CjsonSpec region')
    once(t, '    if c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10 then mini s .top\n', 'CjsonSpec mini')
    once(t, 'def minify (s : List Nat) : Option (List Nat) := mini s .top\n', 'CjsonSpec minify')
    ex = re.findall(r'^example : buffer \[([0-9, ]*)\] = (none|some \[([0-9, ]*)\]) := by decide \+kernel$', t, re.M)
    assert len(ex) == N_EXAMPLES and len(re.findall(r'^example ', t, re.M)) == N_EXAMPLES, (len(ex), 'examples')
    nums = lambda x: [int(y) for y in x.split(',')] if x.strip() else []
    kept = 0
    for a, b, c in ex:
        s = nums(a)
        o = mini(s)
        got = None if o is None else region(s, o)
        want = None if b == 'none' else nums(c)
        assert got == want, ('the mirror differs from an example', s, got, want)
        kept += got is not None
    print(f'  CjsonSpec: the mirror gives all {len(ex)} examples ({kept} with a buffer, {len(ex) - kept} none)')
    out = mini(S)
    assert out is not None
    return out, region(S, out)


HEADER = '''/-
  Row 1053, the witness, stage B: cJSON_Minify's x86 theorems at ONE closed text that the function SHORTENS, " a" (the bytes
  32 and 97 and the NUL: three cells at 0x0C000000). GENERATED by tools/mk_cjson_wit_b.py; do not edit.
  Reused (imported, not repeated): stage A's code facts for `eTyCj` at ilen15 and base0 (S2B/X86WitCj: CCj, PCj, hbytesCj,
  hcanonCj); its four facts that name the layout (needMainCj, needTblCj, stubCj, retcCj, stated of layZ) are restated of
  layCjB: three by the stage A fact and a decided comparison of that one field in the two layouts, the return address's
  decided anew; X86WitZv's address p0Z;
  StoreUnion's facts of a one-region store; the theorems themselves (X86Cj, X86OutCj, TotalCj).
  Spliced (the text of declarations, by counted anchors; the tool's docstring names each): `updW`, `setW`, `region_setW`
  from S2B/X86WitUw.lean lines %d to %d, names kept, into the namespace Brownfield.S2BX.CjB (that file is not imported: its
  imports are another program's); the layout's numbers from S2B/X86WitZv.lean (two argument words); the forms of the store's
  facts, of the layout's proof (18 fields), of the machine and of the driver call from S2B/X86WitDn.lean, cut down from two
  regions to one and from four argument words to two; stage A's forms; the stated form from S2B/TotalCj.lean.
  New: the store σCjB (a zero fill of three cells, one cell set per nonzero byte) and the calls.
  **WHAT THIS SHOWS THAT STAGE A DOES NOT: the buffer after the run differs from the buffer before it, in cells 0 and 1.
  Before, the machine's three words at the buffer are 32, 97, 0 (`startCjB`); after, they are 97, 0, 0
  (`cjson_minify_x86_out_reaches_b_stated`). WHAT IT STILL DOES NOT SHOW: more than ONE text; x86's encoding (the
  instruction lengths are a counting, ilen15, every instruction 15 bytes, not the lengths of encoded instructions);
  anything of a cell other than these three.**
-/
import Brownfield.S2B.X86WitCj
import Brownfield.S2B.StoreUnion
import Brownfield.S2B.TotalCj

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB

'''

SPLICE_HEAD = '''/-! ### one cell of a region set: the three declarations that the header names as spliced, in a namespace of their own -/

namespace CjB

'''

SPLICE_TAIL = '''
end CjB

open CjB (updW setW region_setW)
open Brownfield.STU (fillSt region_fill region_inv wf_region placed_region cells_region union_empty disj_empty)

'''

TEXT_HEAD = '''/-! ### the text " a": a space, then "a"; the SPEC keeps "a" -/

/-- The text: the bytes 32 (a space) and 97. -/
def sCjB : List Nat := %s

/-- What the SPEC keeps of it: the byte 97. -/
def outCjB : List Nat := %s

'''

MINI_DOC = '''
/-- The SPEC's answer for " a" is "a": the space is not kept. -/
'''

STORE = '''
/-! ### the store: one region of three cells at p0Z (32, 97, 0), a zero fill and one cell set per nonzero byte -/

def fCjB : Int → Int := %(F)s
def σCjB : Store := %(SG)s

theorem rCjB : RegionAt p0Z %(N)d fCjB σCjB := %(R)s

theorem wfCjB : σCjB.WF := %(WF)s
theorem plCjB : Placed σCjB := %(PL)s
theorem clCjB : CellsInR σCjB := %(CL)s

'''

R0_DOC = "/-- σCjB's three cells, 32, 97 and 0, are the buffer of the list [32, 97, 0]: each cell closed by the kernel. -/"

LAYOUT_HEAD = '''
/-! ### the layout: stage A's numbers (two argument words under envTop), live = this store's cells -/

/-- Stage A's placement, with the live set this store's own live cells. -/
'''

MACHINE_HEAD = '''/-! ### the machine: the driver's three words, the nonzero cells of the region, the two argument words -/

'''

START_DOC = '''
/-- The machine's three words at the buffer BEFORE the run: 32, 97 and 0, the text and its NUL. -/
'''

DRIVER0_DOC = '''
/-- The driver call at the length word 3. -/
'''

DRIVER_DOC = '''
/-- The same, at the claim's length word: |s| + 1 is 3. -/
'''

FACTS_HEAD = '''
/-! ### the four facts of stage A that name the layout, restated of this one: the same numbers in those fields -/

'''
# Each proof compares ONE FIELD of the two layouts (a `decide` on two numbers) and then uses stage A's fact. The term
# `needMainCj` alone would ask Lean to find `layCjB.bufN` and `layZ.bufN` equal, and it may compare the two STRUCTURES
# first: they differ in `live`, so that comparison goes through the two stores. The return address's fact is decided
# anew, as stage A decides its own: it is one number. No proof here names the other layout: the body must not.
FACT_PROOFS = {
    'needMainCj': 'Nat.le_trans needMainCj (by decide)',
    'needTblCj': 'fun x hx => Nat.le_trans (needTblCj x hx) (by decide)',
    'stubCj': 'Eq.trans (by decide) stubCj',
    'retcCj': 'by decide',
}

ARGS_SRC = 'p0Z sCjB outCjB textCjB miniCjB σCjB Store.empty regionCjB dCjB wfCjBu'
ARGS_X86 = (ARGS_SRC + ' plCjBu\n'
            '  clCjBu (ilen := ilen15) (base := base0) (C := CCj) (p := PCj) (Ly := layCjB) rfl rfl (fun _ => (by decide : 1 ≤ 15)) hbytesCj\n'
            '  needMainCjB needTblCjB layCjB_ok hcanonCj retcCjB stubCjB (cpu := cpuCjB) driverCallCjB rfl hliveCjB')
ROOM = ' (by decide) (by decide)'

# (the call's name, the theorem, its arguments, its docstring)
CALLS = [
    ('cj_noFaultPV_b', 'cj_noFaultPV', ARGS_SRC, 'The source side: no fault at " a".'),
    ('cj_typed_halts_b', 'cj_typed_halts', ARGS_SRC, 'The source side: the typed program has a run that returns at " a".'),
    ('cjson_minify_x86_value_runB', 'cjson_minify_x86_value', ARGS_X86,
     'The value theorem at " a": only the source run stays open.'),
    ('cjson_minify_x86_out_runB', 'cjson_minify_x86_out', ARGS_X86,
     'The out theorem at " a": only the source run stays open.'),
    ('cjson_minify_x86_value_total_b', 'cjson_minify_x86_value_total', ARGS_X86,
     'The value theorem with its run discharged, at " a": the answer or a resource exit.'),
    ('cjson_minify_x86_out_total_b', 'cjson_minify_x86_out_total', ARGS_X86,
     'The out theorem with its run discharged, at " a": the answer or a resource exit.'),
    ('cjson_minify_x86_value_reaches_b', 'cjson_minify_x86_value_reaches', ARGS_X86 + ROOM,
     'At " a", in layCjB\'s room, the compiled program reaches the returned value. No hypothesis is left.'),
    ('cjson_minify_x86_out_reaches_b', 'cjson_minify_x86_out_reaches', ARGS_X86 + ROOM,
     'At " a", in layCjB\'s room, the compiled program reaches its answer. No hypothesis is left.'),
]

STATED_DOC = ('/-- **The out theorem at " a", written out.** From the machine cpuCjB the compiled program PCj reaches a done state\n'
              '    whose words are the value 0, and there the CPU\'s three words at the buffer are 97, 0 and 0. At the start they were\n'
              '    32, 97 and 0: that is `startCjB`, a fact of cpuCjB\'s memory and not a clause of this theorem. Of a cell other than\n'
              '    these three nothing is said. -/\n')

# the data definitions (no axioms line), and the theorems and calls (one axioms line each, in the file's order)
DATA = ['updW', 'setW', 'sCjB', 'outCjB', 'fCjB', 'σCjB', 'layCjB', 'memCjB', 'cpuCjB']
OWN_AXIOMS = ['CjB.region_setW', 'textCjB', 'miniCjB', 'rCjB', 'wfCjB', 'plCjB', 'clCjB', 'wfCjBu', 'plCjBu', 'clCjBu', 'dCjB',
              'regionCjB0', 'regionCjB', 'layCjB_vals', 'rngCjB', 'liveCjB_rng', 'layCjB_ok', 'repCjB', 'startCjB',
              'driverCallCjB0', 'driverCallCjB', 'hliveCjB', 'needMainCjB', 'needTblCjB', 'stubCjB', 'retcCjB']


def main(argv):
    if len(argv) != 2:
        raise SystemExit(__doc__)
    src_dir, out_dir = argv
    rd = lambda name: open(os.path.join(src_dir, 'Brownfield/S2B', name), encoding='utf-8').read()

    # 0. the text, and what the SPEC makes of it
    out, reg = spec(src_dir)
    cells = S + [0]
    n = len(cells)
    changed = [i for i in range(n) if cells[i] != reg[i]]
    assert all(1 <= c <= 255 for c in S) and len(out) < len(S) and len(reg) == n, (S, out, reg)
    assert (cells, out, reg, changed) == ([32, 97, 0], [97], [97, 0, 0], [0, 1]), ('the prose names other numbers', cells, out, reg)
    nz = [(i, b) for i, b in enumerate(cells) if b]
    print(f'  the text {lst(S)}: kept {lst(out)}; the buffer before {lst(cells)}, after {lst(reg)}; cells that differ {changed}')

    # 1. one cell of a region set, from X86WitUw.lean (names kept; the namespace is this file's)
    wu = rd('X86WitUw.lean')
    a3 = '/-- `f` with cell `a` holding `v`. -/\ndef updW '
    three = between(wu, a3, '\n/-! ### The store: NewArgv', 'X86WitUw')
    l0 = wu[:wu.index(a3)].count('\n') + 1
    l1 = l0 + three.count('\n') - 1
    assert re.findall(r'^(?:def|theorem) ([A-Za-z_]+)', three, re.M) == ['updW', 'setW', 'region_setW'], three
    stale(three, ['Uw', 'Nw'], 'X86WitUw')
    print(f'  X86WitUw: lines {l0} to {l1}, names kept: updW setW region_setW')

    # 2. the layout and its values, from X86WitZv.lean; X86WitDn's is the same but for env0
    wz, wd = rd('X86WitZv.lean'), rd('X86WitDn.lean')
    once(wz, 'def p0Z : Int := 0x0C000000\n', 'X86WitZv p0Z')
    lay = between(wz, 'def layZ : S3.Lay3 where\n', "/-- The live cells are the name's two words", 'X86WitZv layout')
    lay = rename(lay, [('layZ', 'layCjB'), ('σZ', 'σCjB')], 'X86WitZv layout')
    stale(lay, ['Z'], 'X86WitZv layout')
    once(lay, '  env0 := 0x1000FFF0\n', 'X86WitZv env0')
    layd = between(wd, 'def layDn : S3.Lay3 where\n', 'theorem rngBDn', 'X86WitDn layout')
    layd = rename(layd, [('layDn', 'layCjB'), ('σd', 'σCjB')], 'X86WitDn layout (the cross-read)')
    assert edit(layd, '  env0 := 0x1000FFE0\n', '  env0 := 0x1000FFF0\n') == lay, 'the two layouts differ in more than env0'

    # 3. from X86WitDn.lean: the store's facts, the range, the live cells, the layout's proof, the machine, the driver call
    for form in ('(updW (fun _ => 0) (aBd + 0) 3)', '(setW (fillSt aBd 11 0) (aBd + 0) 3)',
                 '(region_setW (region_fill _ _ _) (by decide) 3)'):
        once(wd, form, 'X86WitDn store form')
    f, sg, r = '(fun _ => 0)', '(fillSt p0Z %d 0)' % n, '(region_fill _ _ _)'
    for i, b in nz:
        f = '(updW %s (p0Z + %d) %d)' % (f, i, b)
        sg = '(setW %s (p0Z + %d) %d)' % (sg, i, b)
        r = '(region_setW %s (by decide) %d)' % (r, b)
    frag = {}
    for key, s in (('WF', 'wf_region (by decide) rBd'), ('PL', 'placed_region rBd (by decide) (by decide)'),
                   ('CL', 'cells_region rBd (fun a _ => by simp only [fBd, updW]; split_ifs <;> decide)')):
        frag[key] = rename(once(wd, s, 'X86WitDn fragment'), [('Bd', 'CjB')], 'X86WitDn fragment ' + key)
    store = STORE % dict(F=f, SG=sg, R=r, N=n, **frag)
    su = between(wd, 'theorem wfDnu : ', '\ntheorem hPDn', 'X86WitDn store facts')
    su = rename(su, [('wfDn', 'wfCjB'), ('plDn', 'plCjB'), ('clDn', 'clCjB'), ('dDn', 'dCjB'), ('σd', 'σCjB')], 'X86WitDn store facts')
    assert su.count('\n') == 4, su

    rng = between(wd, 'theorem rngBDn : ', 'theorem rngDDn : ', 'X86WitDn range')
    rng = rename(rng, [('rngBDn', 'rngCjB'), ('i < 11 ', 'i < %d ' % n), ('aBd', 'p0Z')], 'X86WitDn range')
    live = between(wd, '/-- Every live cell lies in', 'theorem layDn_ok', 'X86WitDn live cells')
    live = edit(live, '  rcases RDn_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩\n  · exact rngBDn i hi\n  · exact rngDDn i hi\n',
                '  obtain ⟨rfl, rfl⟩ := region_inv rCjB hp\n  exact rngCjB i hi\n')
    live = rename(live, [('layDn', 'layCjB'), ('liveDn_rng', 'liveCjB_rng')], 'X86WitDn live cells')

    ok = between(wd, 'theorem layDn_ok : layDn.Ok where\n', '/-! ### The machine', 'X86WitDn layout proof')
    ok = rename(ok, [('layDn', 'layCjB'), ('liveDn_rng', 'liveCjB_rng'), ('wfDnu', 'wfCjBu'), ('plDnu', 'plCjBu'),
                     ('clDnu', 'clCjBu')], 'X86WitDn layout proof')
    fields = re.findall(r'^  ([a-z0-9_]+) := ', ok, re.M)
    assert len(fields) == 18 and len(set(fields)) == 18, fields
    okz = between(wz, 'theorem layZ_ok : layZ.Ok where\n', '/-! ### W3', 'X86WitZv layout proof')
    okz = rename(okz, [('layZ', 'layCjB'), ('liveZ_cases', 'liveCjB_rng'), ('wfZu', 'wfCjBu'), ('plZu', 'plCjBu'),
                       ('clZu', 'clCjBu')], 'X86WitZv layout proof (the cross-read)')
    assert okz == ok, 'the two layout proofs differ in more than the live cells\' lemma'

    memh = between(wd, 'def memDn : X86.Mem :=\n', '    |>.writeN (VIRC.cellAddr (scaleLay aBd) (BitVec.ofNat 64 0))', 'X86WitDn memory')
    memh = rename(memh, [('layDn', 'layCjB'), ('memDn', 'memCjB')], 'X86WitDn memory')
    assert memh.count('\n') == 4, memh
    cw = once(wd, '    |>.writeN (VIRC.cellAddr (scaleLay aBd) (BitVec.ofNat 64 0)) (scaleMem σd (VIRC.cellAddr (scaleLay aBd) '
              '(BitVec.ofNat 64 0))) 8\n', 'X86WitDn cell write')
    cw = rename(cw, [('aBd', 'p0Z'), ('σd', 'σCjB')], 'X86WitDn cell write')
    aw = once(wd, '    |>.writeN layDn.env0 (scaleLay aDd) 8\n    |>.writeN (layDn.env0 + 8) (BitVec.ofNat 64 2) 8\n', 'X86WitDn words')
    aw = rename(aw, [('layDn', 'layCjB'), ('aDd', 'p0Z')], 'X86WitDn words')
    aw = edit(aw, '(BitVec.ofNat 64 2) 8\n', '(BitVec.ofNat 64 %d) 8\n' % n)
    mem = memh + ''.join(edit(cw, '(BitVec.ofNat 64 0)', '(BitVec.ofNat 64 %d)' % i, 2) for i, _ in nz) + aw + '\n'
    cpu = between(wd, 'def cpuDn : X86.Cpu :=\n', 'theorem repBDn', 'X86WitDn registers')
    cpu = rename(cpu, [('layDn', 'layCjB'), ('memDn', 'memCjB'), ('cpuDn', 'cpuCjB')], 'X86WitDn registers')
    rep = between(wd, 'theorem repBDn : ', 'theorem repDDn : ', 'X86WitDn read-back')
    rep = rename(rep, [('repBDn', 'repCjB'), ('i < 11 ', 'i < %d ' % n), ('aBd', 'p0Z'), ('memDn', 'memCjB'), ('σd', 'σCjB')],
                 'X86WitDn read-back')

    dst = once(wd, 'theorem driverCallDn :\n    S3.DriverCall layDn [scaleLay aDd, BitVec.ofNat 64 2, scaleLay aBd, BitVec.ofNat 64 11] '
               '(scaleMem (σd ⊎ Store.empty)) cpuDn where\n', 'X86WitDn driver call')
    dst = edit(dst, '[scaleLay aDd, BitVec.ofNat 64 2, scaleLay aBd, BitVec.ofNat 64 11]', '[scaleLay p0Z, BitVec.ofNat 64 %d]' % n)
    dst = rename(dst, [('driverCallDn', 'driverCallCjB0'), ('layDn', 'layCjB'), ('σd', 'σCjB'), ('cpuDn', 'cpuCjB')],
                 'X86WitDn driver call')
    dhead = between(wd, '  stopped := by decide\n', '    rcases RDn_inv hp with', 'X86WitDn driver fields')
    assert dhead.endswith('    rw [union_empty] at hp ⊢\n') and dhead.count('\n') == 12, dhead
    dmid = '    obtain ⟨rfl, rfl⟩ := region_inv rCjB hp\n    exact repCjB i hi\n'
    wh = once(wd, '  words := by\n    intro j hj\n    match j, hj with\n', 'X86WitDn words head')
    w0 = once(wd, '    | 0, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel\n', 'X86WitDn word case')
    wt = once(wd, '    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega\n  hi := by decide\n  stk := by decide\n',
              'X86WitDn words tail')
    driver = (dst + dhead + dmid + wh + ''.join(edit(w0, '| 0, _', '| %d, _' % k) for k in range(2))
              + edit(wt, '| n + 4, h', '| n + 2, h'))
    hl = once(wd, 'theorem hliveDn : ∀ a, VIRBridge.Live (σd ⊎ Store.empty) scaleLay a → layDn.live a := fun _ h => h\n',
              'X86WitDn hlive')
    hl = rename(hl, [('hliveDn', 'hliveCjB'), ('σd', 'σCjB'), ('layDn', 'layCjB')], 'X86WitDn hlive')

    # 4. from X86WitCj.lean (stage A): the forms of the text's facts and of the region, the four facts, the argument list
    wc = rd('X86WitCj.lean')
    for nme in ('CCj', 'PCj', 'hbytesCj', 'hcanonCj'):
        assert len(re.findall(r'^(?:theorem|def) %s\b' % nme, wc, re.M)) == 1, ('stage A does not declare once', nme)
    tx = once(wc, 'theorem textCjA : CJV.Text sCjA := by unfold CJV.Text; decide\n', 'X86WitCj text')
    tx = rename(tx, [('CjA', 'CjB')], 'X86WitCj text')
    mn = once(wc, 'theorem miniCjA : CJM.minify sCjA = some sCjA := by decide +kernel\n', 'X86WitCj minify')
    mn = rename(edit(mn, 'some sCjA', 'some outCjB'), [('CjA', 'CjB')], 'X86WitCj minify')
    r0 = between(wc, "/-- σZ's two cells, 97 and 0, are the buffer of the list [97, 0]. -/\n",
                 '/-- The same, in the words of the claim', 'X86WitCj region')
    r0 = edit(r0, "/-- σZ's two cells, 97 and 0, are the buffer of the list [97, 0]. -/", R0_DOC)
    r0 = edit(r0, 'theorem regionCjA0 : RegionAt p0Z 2 (CJV.bufAt p0Z [97, 0]) σZ :=',
              'theorem regionCjB0 : RegionAt p0Z %d (CJV.bufAt p0Z %s) σCjB :=' % (n, lst(cells)))
    r0 = edit(r0, 'have h2 : a = p0Z ∨ a = p0Z + 1 := by omega',
              'have h2 : %s := by omega' % ' ∨ '.join('a = p0Z' if i == 0 else 'a = p0Z + %d' % i for i in range(n)))
    r0 = edit(r0, 'rcases h2 with rfl | rfl <;> decide +kernel) regionZ',
              'rcases h2 with %s <;> decide +kernel) rCjB' % ' | '.join(['rfl'] * n))
    rg = once(wc, '/-- The same, in the words of the claim: |s| + 1 cells, the text and its NUL. -/\n'
              'theorem regionCjA : RegionAt p0Z (sCjA.length + 1) (CJV.bufAt p0Z (sCjA ++ [0])) σZ := regionCjA0\n', 'X86WitCj claim')
    rg = rename(rg, [('CjA', 'CjB'), ('σZ', 'σCjB')], 'X86WitCj claim')
    dc = once(wc, 'theorem driverCallCjA :\n    S3.DriverCall layZ [scaleLay p0Z, BitVec.ofNat 64 (sCjA.length + 1)] '
              '(scaleMem (σZ ⊎ Store.empty)) cpuZ :=\n  driverCall_z\n', 'X86WitCj driver call')
    dc = rename(dc, [('CjA', 'CjB'), ('σZ', 'σCjB'), ('layZ', 'layCjB'), ('cpuZ', 'cpuCjB'), ('driverCall_z', 'driverCallCjB0')],
                'X86WitCj driver call')
    facts = ''
    for nme in ('needMainCj', 'needTblCj', 'stubCj', 'retcCj'):
        m = re.findall(r'^theorem %s : (.*) := by decide(?: \+kernel)?$' % nme, wc, re.M)
        assert len(m) == 1 and m[0].count('layZ') == 1, ('stage A fact', nme, m)
        facts += 'theorem %sB : %s := %s\n' % (nme, rename(m[0], [('layZ', 'layCjB')], 'X86WitCj ' + nme), FACT_PROOFS[nme])
    assert sum(facts.count(k) for k in FACT_PROOFS) == 3 + len(FACT_PROOFS), 'a stage A fact is used other than once'
    a_call = 'def cjson_minify_x86_out_reaches_a := cjson_minify_x86_out_reaches '
    a_args = between(wc, a_call, '\n\n/-- **The out theorem', 'X86WitCj arguments')[len(a_call):]
    a_args = rename(a_args,[('sCjA sCjA', 'sCjB outCjB'), ('CjA', 'CjB'), ('σZ', 'σCjB'), ('dZ', 'dCjB'), ('wfZu', 'wfCjBu'),
                             ('plZu', 'plCjBu'), ('clZu', 'clCjBu'), ('layZ', 'layCjB'), ('cpuZ', 'cpuCjB'), ('hliveZ', 'hliveCjB'),
                             ('needMainCj', 'needMainCjB'), ('needTblCj', 'needTblCjB'), ('retcCj', 'retcCjB'),
                             ('stubCj', 'stubCjB')], 'X86WitCj arguments (the cross-read)')
    assert a_args == ARGS_X86 + ROOM, 'the argument list is not stage A\'s under the renames'

    # 5. the stated form of the out theorem, from TotalCj.lean; the start's clause from the same
    tc = rd('TotalCj.lean')
    start = 'theorem cjson_minify_x86_out_reaches '
    room = ('    (hEnv : 8 * 53 ≤ Ly.env0.toNat - Ly.envLo.toNat) (hStk : 16 * (2 + 2) + 8 ≤ Ly.rsp0.toNat + 8 - Ly.stkLo.toNat) :\n')
    thm = between(tc, start, ' := by\n  obtain ⟨σ\', h⟩ := cjson_minify_x86_out_total', 'TotalCj')
    assert thm.count(room) == 1
    st = thm[thm.index(room) + len(room):]
    st = edit(st, 'S3.R3 C p Ly ', 'S3.R3 CCj PCj layCjB ')
    st = edit(st, 'X86.runP p mm cpu)', 'X86.runP PCj mm cpuCjB)', 2)
    st = edit(st, 'i < s.length + 1 ', 'i < %d ' % n)
    st = edit(st, '(scaleLay json)', '(scaleLay p0Z)')
    st = edit(st, '(CJM.region s out)', lst(reg))
    for w in (' s.', ' s ', ' out', 'json', ' Ly', ' cpu)', ' C ', ' p '):
        assert w not in st, ('stated form: left over', w)
    assert st.startswith('    ∃ σ\' mm, ') and st.rstrip().endswith('0)))'), st
    sc = st[st.index('∀ i : Nat, i < %d → ' % n):].rstrip()[:-1]
    sc = edit(sc, '(X86.runP PCj mm cpuCjB).mem.readN', 'cpuCjB.mem.readN')
    sc = edit(sc, lst(reg), lst(cells))
    sc = edit(sc, '\n            BitVec.ofInt 64', '\n    BitVec.ofInt 64')
    assert sc.count('(') == sc.count(')') and sc.count('\n') == 1, sc
    start_thm = 'theorem startCjB : ' + sc + ' := by decide +kernel\n'

    calls = '\n/-! ### the theorems at " a" -/\n\n'
    for name, thm_name, args, doc in CALLS:
        calls += f'/-- {doc} -/\ndef {name} := {thm_name} {args}\n\n'
    calls += STATED_DOC + 'theorem cjson_minify_x86_out_reaches_b_stated :\n' + st + ' :=\n  cjson_minify_x86_out_reaches_b\n\n'

    tail = 'end Brownfield.S2BX\n\n#check @Brownfield.S2BX.cjson_minify_x86_out_reaches_b\n'
    names = OWN_AXIOMS + [c[0] for c in CALLS] + ['cjson_minify_x86_out_reaches_b_stated']
    for nme in names:
        tail += f'#print axioms Brownfield.S2BX.{nme}\n'

    header = HEADER % (l0, l1)
    body = (SPLICE_HEAD + three + SPLICE_TAIL + TEXT_HEAD % (lst(S), lst(out)) + tx + MINI_DOC + mn + store + su + '\n' + r0
            + rg + LAYOUT_HEAD + lay + rng + '\n' + live + ok + MACHINE_HEAD + mem + cpu + rep + START_DOC + start_thm
            + DRIVER0_DOC + driver + DRIVER_DOC + dc + '\n' + hl + FACTS_HEAD + facts + calls + tail)
    t = header + body
    assert not re.search(r'%\(?[A-Za-z0-9_]*\)?[ds]', t), 'an unformatted placeholder survives'
    for s in ('Dn', 'Uw', 'CjA', 'Bd', 'Dd', 'σd', 'σZ', 'layZ', 'cpuZ', 'memZ', 'regionZ', 'driverCall_z'):
        stale(body, [s], 'the body')
    z = sorted({x for x in TOK.findall(body) if 'Z' in x})
    assert z == ['p0Z'], ('a name of the count\'s witness other than its address', z)
    for nme in names + DATA:
        short = nme.split('.')[-1]
        assert len(re.findall(r'^(?:theorem|def) %s(?![A-Za-z0-9_\'])' % re.escape(short), t, re.M)) == 1, ('declared other than once', nme)
    assert len(re.findall(r'^(?:theorem|def) ', t, re.M)) == len(names) + len(DATA), 'a declaration that is in neither list'
    assert '\t' not in t and not re.search(r' +$', t, re.M), 'a tab or a trailing blank'
    out_path = os.path.join(out_dir, 'X86WitCjB.lean')
    open(out_path, 'x', encoding='utf-8').write(t)
    print('written %s; lines %d; calls %d; #print axioms lines %d; declarations %d' % (
        out_path, t.count('\n'), len(CALLS), len(names), len(names) + len(DATA)))


if __name__ == '__main__':
    main(sys.argv[1:])
