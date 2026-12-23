#!/usr/bin/env python3
"""mk_wit_dn_m2.py — STATUS-vir row 876, PRICE-MUSL-M2-X86 step B: the agent-written musl fix M2's two x86 statements applied
at ONE instance, every premise closed but the source run. tools/mk_wit_dn.py (v1.1.2's, row 855) re-aimed at M2 by an exact
ordered token rename (`Dn` → `DnM2` everywhere but the protected GreenDnJ and DnClaim; dn_x86j_ → dnM2_x86j_; Γdn, BBD; the
row and price) and these hand edits: the application passes M2's fuel `DNS.dnBoundM2 src space`, the result `rDnM2` (read off
the spec at the instance) and `hSpecDnM2` (by `decide +kernel`); `censusDnM2` ties the instance to DnSpecM2.lean's census line
(read by `census()`, never typed); the probe's header is FORMATTED (v1.1.2's was not); msgOf is opened.
(v1.1.2's own lineage: the W twin's X86WitUw.lean, row 830, green at bf-930, re-aimed at TWO regions.)

usage: python3 -I tools/mk_wit_dn_m2.py --probe OUT.lean     (the declared probe, NOT of record; OUT opened 'x')
       python3 -I tools/mk_wit_dn_m2.py --promote GREEN_LOG [--outdir DIR]
         attempts/WitDnM2Probe.lean (green at GREEN_LOG) → DIR/Brownfield/S2B/X86WitDnM2.lean and the reds attempts/X86WitDnM2RedL.lean
         and attempts/X86WitDnM2RedS.lean (each ONE code line changed), printing each red's sites (RED-SITE file L:C).

The instance: S1b's D4 CONTENTS (GreenDnJ's `msgD4`, `destD4`, `endD4`, `srcD4`, `spaceD4`, read, never typed) at the addresses
step M measured (base 0x0C000000, dest 0x0D000000; PRICE ADDENDUM 1), `eTyDnM2 en src space`, CodeDnM2's facts (row 876 step C).
GENERATED from D4's lines: base's store (a zero fill, then ONE `setW`/`updW`/`region_setW` per NONZERO byte), dest's (a fill: its
cells are one value), the machine's cell writes (every nonzero cell, both regions), the four argument words in Γ₀'s order
[dest, Ld, base, Lb], the range and read-back lemmas, the premises B1, SpaceOK, MsgLen, Bytes (by `decide` at the instance).
SPLICED from X86WitUw.lean by anchors (each asserted to occur once; names substituted, and no `Uw` may survive): the layout
`layUw` and `layUw_vals` (env0 moved to envTop − 32: four words end exactly at envTop, as W's eight did), the layout proof
`layUw_ok`, `cpuUw`, `stubUw`. REUSED, not copied: W's generic `region_setW` (`open Brownfield.S2BUw (updW setW region_setW)`).
ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
"""
import ast
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
TAG = '  ASSUMED (B1, T\'s ONE-REGION rule): end and src are offsets into base\'s region within its length.\n'
ABASE, ADEST = '0x0C000000', '0x0D000000'


def refuse(msg):
    print('mk_wit_dn_m2: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def read(rel):
    return open(os.path.join(HERE, rel), encoding='utf-8').read()


def once(t, old, new):
    if t.count(old) != 1:
        refuse('anchor occurs %d times: %r' % (t.count(old), old[:80]))
    return t.replace(old, new)


def cut(t, start, end):
    """t from the line starting `start` up to (not including) the line starting `end`; each anchor once."""
    if t.count(start) != 1 or t.count(end) != 1:
        refuse('splice anchors %r (%d) / %r (%d)' % (start[:40], t.count(start), end[:40], t.count(end)))
    return t[t.index(start):t.index(end)]


REN = [('layUw_vals', 'layDnM2_vals'), ('layUw_ok', 'layDnM2_ok'), ('liveUw_rng', 'liveDnM2_rng'), ('layUw', 'layDnM2'),
       ('wfUwu', 'wfDnM2u'), ('plUwu', 'plDnM2u'), ('clUwu', 'clDnM2u'), ('cpuUw', 'cpuDnM2'), ('memUw', 'memDnM2'),
       ('stubUw', 'stubDnM2'), ('CUw', 'CDnM2')]


def rename(t):
    for a, b in REN:
        t = t.replace(a, b)
    t = re.sub(r'σw(?![A-Za-z0-9_])', 'σd', t)
    if 'Uw' in t or re.search(r'σw(?![A-Za-z0-9_])', t):
        refuse('a W name survives the substitution: %r' % t[max(0, t.find('Uw') - 40):t.find('Uw') + 20])
    return t


def d4():
    t = read('Brownfield/GreenDnJ.lean')
    v = {}
    for n in ('msgD4', 'destD4', 'endD4', 'srcD4', 'spaceD4'):
        m = re.findall(r'^def %s : (?:List Int|Int) := (.*)$' % n, t, re.M)
        if len(m) != 1:
            refuse('def %s: %d lines' % (n, len(m)))
        v[n] = ast.literal_eval(m[0])
    msg, dest = v['msgD4'], v['destD4']
    if not (0 <= v['srcD4'] <= v['endD4'] <= len(msg) and len(dest) == v['spaceD4'] and v['endD4'] <= 65535):
        refuse('D4 does not meet B1, SpaceOK, MsgLen')
    if len(set(dest)) != 1 or not all(0 <= b <= 255 for b in msg + dest):
        refuse('dest is not one value, or a cell is not a byte')
    return msg, dest, v['endD4'], v['srcD4'], v['spaceD4']


def census(msg, en, src, space):
    """DnSpecM2.lean's kernel-checked census line at this instance: (its `-- case …` label, the right side after `=`); refused
    unless exactly one `example : dnOutM2 <msg> en src space (dnBoundM2 src space) = … := by decide +kernel` line matches."""
    t = read('Brownfield/DnSpecM2.lean').split('\n')
    lhs = 'example : dnOutM2 [%s] %d %d %d (dnBoundM2 %d %d) = ' % (', '.join(str(b) for b in msg), en, src, space, src, space)
    tail = ' := by decide +kernel'
    hits = [k for k, l in enumerate(t) if l.startswith(lhs) and l.endswith(tail)]
    if len(hits) != 1:
        refuse('DnSpecM2.lean: %d census lines at this instance' % len(hits))
    k = hits[0]
    if not t[k - 1].startswith('-- case '):
        refuse('the census line has no `-- case` label above it')
    return t[k - 1][len('-- '):], t[k][len(lhs):-len(tail)]


def probe(out):
    msg, dest, en, src, space = d4()
    LB, LD, DV = len(msg), len(dest), dest[0]
    nz = [(i, b) for i, b in enumerate(msg) if b]
    P = '%d %d %d' % (en, src, space)
    L2 = '(lower2T ΓdnM2 (eTyDnM2 %s) [])' % P
    fB, sB, rB = '(fun _ => 0)', '(fillSt aBd %d 0)' % LB, '(region_fill _ _ _)'
    for i, b in nz:
        fB = '(updW %s (aBd + %d) %d)' % (fB, i, b)
        sB = '(setW %s (aBd + %d) %d)' % (sB, i, b)
        rB = '(region_setW %s (by decide) %d)' % (rB, b)
    wu = read('Brownfield/S2B/X86WitUw.lean')
    lay = cut(wu, 'def layUw : S3.Lay3 where', 'theorem rngNUw')
    lay = once(lay, '  env0 := 0x1000FFC0\n', '  env0 := 0x1000FFE0\n')
    lay = rename(lay)
    layok = rename(cut(wu, 'theorem layUw_ok : layUw.Ok where', '/-! ### The machine'))
    cpu = rename(cut(wu, 'def cpuUw : X86.Cpu :=', 'theorem repNUw'))
    stub = rename(cut(wu, 'set_option maxRecDepth 200000 in\nset_option maxHeartbeats 4000000 in\ntheorem stubUw',
                      'theorem needMainLUw'))
    cells = [('aBd', i) for i, _ in nz] + [('aDd', i) for i in range(LD) if DV]
    mem = ''.join('    |>.writeN (VIRC.cellAddr (scaleLay %s) (BitVec.ofNat 64 %d)) (scaleMem σd (VIRC.cellAddr (scaleLay %s) '
                  '(BitVec.ofNat 64 %d))) 8\n' % (a, i, a, i) for a, i in cells)
    words = ['scaleLay aDd', 'BitVec.ofNat 64 %d' % LD, 'scaleLay aBd', 'BitVec.ofNat 64 %d' % LB]
    mem += ''.join('    |>.writeN %s (%s) 8\n' % ('layDnM2.env0' if k == 0 else '(layDnM2.env0 + %d)' % (8 * k), w)
                   for k, w in enumerate(words))
    wm = ''.join('    | %d, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel\n' % k
                 for k in range(len(words)))
    rng = lambda nm, a, n: ('theorem %s : ∀ i, i < %d → 0x60000000 ≤ (VIRC.cellAddr (scaleLay %s) (BitVec.ofNat 64 i)).toNat ∧\n'
                            '    (VIRC.cellAddr (scaleLay %s) (BitVec.ofNat 64 i)).toNat ≤ 0x79000000 := by decide +kernel\n'
                            % (nm, n, a, a))
    rep = lambda nm, a, n: ('theorem %s : ∀ i, i < %d → memDnM2.readN (VIRC.cellAddr (scaleLay %s) (BitVec.ofNat 64 i)) 8 =\n'
                            '    scaleMem σd (VIRC.cellAddr (scaleLay %s) (BitVec.ofNat 64 i)) := by decide +kernel\n'
                            % (nm, n, a, a))
    # M2's x86 theorems take the fuel n and the spec's result r after gd, and hSpec after Bytes (RESULTS-DN-M2-X86-X12)
    app = lambda thm: ('  %s %s aBd aDd %d %d fBd (fun _ => %d) (DNS.dnBoundM2 %d %d) rDnM2 hB1DnM2 hSpDnM2 hMsgDnM2 bytesPreDnM2\n'
                       '    hSpecDnM2 σd Store.empty hPDnM2 dDnM2 wfDnM2u plDnM2u\n'
                       '    clDnM2u hBRDnM2 hDRDnM2 (ilen := ilen15) (xbase := base0) (C := CDnM2) (p := PDnM2) (Ly := layDnM2) rfl rfl\n'
                       '    (fun _ => (by decide : 1 ≤ 15)) hbytesDnM2 needMainLDnM2 needTblLDnM2 layDnM2_ok hcanonDnM2 retcDnM2 stubDnM2 (cpu := cpuDnM2)\n'
                       '    driverCallDnM2 rfl hliveDnM2\n' % (thm, P, LB, LD, DV, src, space))
    ccase, cout = census(msg, en, src, space)
    # the header is FORMATTED here (v1.1.2's mk_wit_dn.py left it unformatted: `%` binds tighter than `+`, so its
    # X86WitDn.lean header carries the literal %(LB)d … placeholders; that file is not edited)
    text = ('''/-
  STATUS-vir row 876 (PRICE-MUSL-M2-X86 step B; declared probe, NOT of record; GENERATED by tools/mk_wit_dn_m2.py --probe):
  the agent-written musl fix M2's __dn_expand two x86 statements at S1b's D4 CONTENTS at placed addresses: a TWO-region store
  (base %(LB)d bytes at %(AB)s, %(NZ)d nonzero; dest %(LD)d cells of %(DV)d at %(AD)s), the layout with four argument words in
  Γ₀'s order, the machine, M2's spec at the instance (its result read off the spec, at walkM2_ends' fuel), and TWO applications,
  X1 `dnM2_x86j_value` and X2 `dnM2_x86j_out` at `eTyDnM2 %(P)s` with CodeDnM2's facts. Only the source run stays open in each.
  W's X86WitUw form; its generic `region_setW` reused. Zero cells are not written: x86lean's memory reads 0 there.
''' % dict(LB=LB, LD=LD, DV=DV, AB=ABASE, AD=ADEST, NZ=len(nz), P=P) + TAG + '''-/
import Brownfield.S2B.CodeDnM2
import Brownfield.S2B.StoreUnion
import Brownfield.S2B.X86WitUw

namespace Brownfield.S2BDnM2
open Brownfield.S2BX Brownfield.STU Brownfield.BB Brownfield.BBDM2
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.DNV (B1 Bytes MsgLen SpaceOK msgOf)
open Brownfield.S2BUw (updW setW region_setW)

/-! ### The store: base ⊎ dest -/

def aBd : Int := %(AB)s
def aDd : Int := %(AD)s

def fBd : Int → Int := %(FB)s
def σBd : Store := %(SB)s
def σDd : Store := fillSt aDd %(LD)d %(DV)d
def σd : Store := σBd ⊎ σDd

theorem rBd : RegionAt aBd %(LB)d fBd σBd := %(RB)s
theorem rDd : RegionAt aDd %(LD)d (fun _ => %(DV)d) σDd := region_fill _ _ _

theorem wfBd : σBd.WF := wf_region (by decide) rBd
theorem wfDd : σDd.WF := wf_region (by decide) rDd
theorem aBDd : Apart σBd σDd := apart_region rBd rDd (Or.inl (by decide))
theorem wfDnM2 : σd.WF := wf_union wfBd wfDd aBDd

theorem plDnM2 : Placed σd :=
  placed_union (placed_region rBd (by decide) (by decide)) (placed_region rDd (by decide) (by decide))

theorem clDnM2 : CellsInR σd :=
  cells_union (cells_region rBd (fun a _ => by simp only [fBd, updW]; split_ifs <;> decide))
    (cells_region rDd (fun _ _ => by decide))

theorem wfDnM2u : Store.WF (σd ⊎ Store.empty) := by rw [union_empty]; exact wfDnM2
theorem plDnM2u : Placed (σd ⊎ Store.empty) := by rw [union_empty]; exact plDnM2
theorem clDnM2u : CellsInR (σd ⊎ Store.empty) := by rw [union_empty]; exact clDnM2
theorem dDnM2 : Store.Disj σd Store.empty := disj_empty σd

theorem hPDnM2 : (RegionAt aBd %(LB)d fBd ∗ RegionAt aDd %(LD)d (fun _ => %(DV)d)) σd :=
  sep_union (disj_of_apart wfBd wfDd aBDd) rBd rDd

theorem hBRDnM2 : (σd ⊎ Store.empty).R.lookup aBd = some %(LB)d := by
  rw [union_empty]; exact lookupR_left (region_lookup rBd)
theorem hDRDnM2 : (σd ⊎ Store.empty).R.lookup aDd = some %(LD)d := by
  rw [union_empty]; exact lookupR_right wfBd wfDd aBDd (region_lookup rDd)

theorem RDnM2_inv {p : Int} {n : Nat} (h : σd.R.lookup p = some n) : (p = aBd ∧ n = %(LB)d) ∨ (p = aDd ∧ n = %(LD)d) := by
  have h' : (σBd ⊎ σDd).R.lookup p = some n := h
  rcases lookupU h' with h1 | h1
  · exact Or.inl (region_inv rBd h1)
  · exact Or.inr (region_inv rDd h1)

/-! ### DnClaim's premises at this instance -/

theorem hB1DnM2 : B1 %(LB)d %(EN)d %(SRC)d := by decide
theorem hSpDnM2 : SpaceOK %(LD)d %(SPACE)d := by decide
theorem hMsgDnM2 : MsgLen %(EN)d := by decide
theorem bytesPreDnM2 : Bytes aBd %(LB)d fBd := DNV.bytes_of_nat _ _ _ (by decide)

/-! ### M2's spec at this instance, at walkM2_ends' fuel (`DNS.dnBoundM2 src space`) -/

/-- The spec's result at the witness's message, read off the spec itself (never typed). -/
def rDnM2 : Int × List Int :=
  (DNS.dnSpecM2 (msgOf aBd fBd %(EN)d) %(EN)d %(SRC)d %(SPACE)d (DNS.dnBoundM2 %(SRC)d %(SPACE)d)).getD (0, [])
theorem hSpecDnM2 : DNS.dnSpecM2 (msgOf aBd fBd %(EN)d) %(EN)d %(SRC)d %(SPACE)d (DNS.dnBoundM2 %(SRC)d %(SPACE)d) = some rDnM2 := by
  decide +kernel
/-- DnSpecM2.lean's census line for this instance (%(CASE)s; its right side read from that file), at the witness's message. -/
theorem censusDnM2 : DNS.dnOutM2 (msgOf aBd fBd %(EN)d) %(EN)d %(SRC)d %(SPACE)d (DNS.dnBoundM2 %(SRC)d %(SPACE)d) = %(OUT)s := by
  decide +kernel

/-! ### The layout: four argument words, live = σd's cells -/

''' % dict(LB=LB, LD=LD, DV=DV, AB=ABASE, AD=ADEST, NZ=len(nz), P=P, FB=fB, SB=sB, RB=rB, EN=en, SRC=src, SPACE=space,
           CASE=ccase, OUT=cout)
            + lay + rng('rngBDnM2', 'aBd', LB) + rng('rngDDnM2', 'aDd', LD) + '''
/-- Every live cell lies in [0x60000000, 0x79000000]: above the env, stack, buffer and control block. -/
theorem liveDnM2_rng {c : W} (h : layDnM2.live c) : 0x60000000 ≤ c.toNat ∧ c.toNat ≤ 0x79000000 := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := h
  rw [union_empty] at hp
  rcases RDnM2_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rngBDnM2 i hi
  · exact rngDDnM2 i hi

''' + layok + '''/-! ### The machine: the driver's words, the nonzero live cells, the four argument words in Γ₀'s order -/

def memDnM2 : X86.Mem :=
  X86.Mem.empty.writeN layDnM2.rsp0 layDnM2.ret0 8
    |>.writeN (layDnM2.cb + 16) layDnM2.envLo 8
    |>.writeN (layDnM2.cb + 24) layDnM2.stkLo 8
''' + mem + '\n' + cpu + rep('repBDnM2', 'aBd', LB) + rep('repDDnM2', 'aDd', LD) + '''
theorem driverCallDnM2 :
    S3.DriverCall layDnM2 [%(WORDS)s] (scaleMem (σd ⊎ Store.empty)) cpuDnM2 where
  stopped := by decide
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide +kernel
  cb16 := by decide +kernel
  cb24 := by decide +kernel
  rep := by
    intro a h
    obtain ⟨p, n, i, hp, hi, rfl⟩ := h
    rw [union_empty] at hp ⊢
    rcases RDnM2_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact repBDnM2 i hi
    · exact repDDnM2 i hi
  words := by
    intro j hj
    match j, hj with
%(WM)s    | n + %(NW)d, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by decide
  stk := by decide

theorem hliveDnM2 : ∀ a, VIRBridge.Live (σd ⊎ Store.empty) scaleLay a → layDnM2.live a := fun _ h => h
theorem retcDnM2 : X86.canonical layDnM2.ret0 = true := by decide

''' % dict(WORDS=', '.join(words), WM=wm, NW=len(words)) + stub + '''theorem needMainLDnM2 : S3.needW %(L2)s.1 ≤ layDnM2.bufN := Nat.le_trans needMainDnM2 (by decide)
theorem needTblLDnM2 : ∀ x ∈ %(L2)s.2, S3.needW x.2 ≤ layDnM2.bufN :=
  fun x hx => Nat.le_trans (needTblDnM2 x hx) (by decide)

/-! ### The two statements at this instance: every premise closed but the source run -/

/-- **dnM2_x86j_value (X1) at D4's contents**: only the source run stays a hypothesis. -/
def dnM2_x86j_value_d4 :=
''' % dict(L2=L2) + app('dnM2_x86j_value') + '''
/-- **dnM2_x86j_out (X2) at the same instance**: the same premises, the same arguments. -/
def dnM2_x86j_out_d4 :=
''' + app('dnM2_x86j_out') + '''
end Brownfield.S2BDnM2

#check @Brownfield.S2BDnM2.dnM2_x86j_value_d4
#check @Brownfield.S2BDnM2.dnM2_x86j_out_d4
#print axioms Brownfield.S2BDnM2.wfDnM2
#print axioms Brownfield.S2BDnM2.bytesPreDnM2
#print axioms Brownfield.S2BDnM2.hSpecDnM2
#print axioms Brownfield.S2BDnM2.censusDnM2
#print axioms Brownfield.S2BDnM2.layDnM2_ok
#print axioms Brownfield.S2BDnM2.driverCallDnM2
#print axioms Brownfield.S2BDnM2.dnM2_x86j_value_d4
#print axioms Brownfield.S2BDnM2.dnM2_x86j_out_d4
''')
    # a local that rebinds the output path would write the probe elsewhere (this port's first dry run wrote it to a file named by
    # the census's right side, through a local named `out`): refuse any path that is not a .lean file
    if not out.endswith('.lean'):
        refuse('the output path %r is not a .lean file (a local rebinding `out`?)' % out)
    if os.path.exists(out):
        refuse('%s exists' % out)
    with open(out, 'x', encoding='utf-8') as f:
        f.write(text)
    print('wrote %s: %d lines; base %d bytes (%d nonzero) at %s, dest %d cells of %d at %s; eTyDnM2 %s; machine cells %d, words %d' %
          (out, text.count('\n'), LB, len(nz), ABASE, LD, DV, ADEST, P, len(cells), len(words)))


PROBE_TAG = 'declared probe, NOT of record; GENERATED by tools/mk_wit_dn_m2.py --probe'


def col_of(lines, ln, needle):
    """1-based line ln's 0-based codepoint column of needle (once on that line)."""
    s = lines[ln - 1]
    if s.count(needle) != 1:
        refuse('%r occurs %d times on line %d' % (needle, s.count(needle), ln))
    return s.index(needle)


def promote(green_log, outdir):
    """--promote: attempts/WitDnM2Probe.lean (green at GREEN_LOG) → Brownfield/S2B/X86WitDnM2.lean and two reds, each ONE code line
    changed (and the header). RED L (the layout's): env0 one word higher, so the four words end past envTop (W's RED L).
    RED S (the instance's dest premise): `SpaceOK Ld space` claimed at space + 1, so its `decide` fails AND each of the two
    applications, which pass it at the instance's space, mismatches (three errors)."""
    if 'saltbuild EXIT=0' not in read(green_log):
        refuse('%s did not read EXIT=0' % green_log)
    src = read('attempts/WitDnM2Probe.lean')
    gl = os.path.basename(green_log)[:-len('.log')]
    lib = once(src, PROBE_TAG, 'GENERATED by tools/mk_wit_dn_m2.py --promote from attempts/WitDnM2Probe.lean, green at %s; do not '
               'edit' % gl)
    _, dest, _, _, space = d4()
    red_l = once(lib, '  env0 := 0x1000FFE0\n', '  env0 := 0x1000FFE8\n')
    red_l = once(red_l, 'GENERATED by tools/mk_wit_dn_m2.py --promote', 'RED L, GENERATED by tools/mk_wit_dn_m2.py --promote: ONE '
                 'change, env0 one word higher, so the four words end past envTop;')
    sp_old = 'theorem hSpDnM2 : SpaceOK %d %d := by decide\n' % (len(dest), space)
    red_s = once(lib, sp_old, 'theorem hSpDnM2 : SpaceOK %d %d := by decide\n' % (len(dest), space + 1))
    red_s = once(red_s, 'GENERATED by tools/mk_wit_dn_m2.py --promote', 'RED S, GENERATED by tools/mk_wit_dn_m2.py --promote: ONE '
                 'change, SpaceOK claimed at space + 1 (dest holds space cells);')
    outs = [('Brownfield/S2B/X86WitDnM2.lean', lib), ('attempts/X86WitDnM2RedL.lean', red_l), ('attempts/X86WitDnM2RedS.lean', red_s)]
    for rel, text in outs:
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text)
        print('%s: %d lines' % (rel, text.count('\n')))
    ls = red_l.split('\n')
    hl = [n + 1 for n, l in enumerate(ls) if l.strip() == 'hi := by decide']
    if len(hl) != 1:
        refuse('RED L: %d `hi := by decide` lines' % len(hl))
    print('RED-SITE attempts/X86WitDnM2RedL.lean %d:%d (driverCallDnM2\'s hi, its decide)' % (hl[0], col_of(ls, hl[0], 'decide')))
    ls = red_s.split('\n')
    k = [n + 1 for n, l in enumerate(ls) if l.startswith('theorem hSpDnM2 ')]
    print('RED-SITE attempts/X86WitDnM2RedS.lean %d:%d (hSpDnM2\'s decide)' % (k[0], col_of(ls, k[0], 'decide')))
    apps = [n + 1 for n, l in enumerate(ls) if l.startswith('  dnM2_x86j_') and ' hSpDnM2 ' in l]
    if len(apps) != 2:
        refuse('RED S: %d application lines naming hSpDnM2' % len(apps))
    for n in apps:
        print('RED-SITE attempts/X86WitDnM2RedS.lean %d:%d (hSpDnM2 in an application)' % (n, col_of(ls, n, ' hSpDnM2 ') + 1))


def main(argv):
    if len(argv) == 3 and argv[1] == '--probe':
        probe(argv[2])
        return 0
    if len(argv) in (3, 5) and argv[1] == '--promote' and (len(argv) == 3 or argv[3] == '--outdir'):
        promote(argv[2], argv[4] if len(argv) == 5 else HERE)
        return 0
    print(__doc__)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
