#!/usr/bin/env python3
"""mk_wit_dn.py — STATUS-vir row 855, PRICE-MUSL-DN-X86-WITNESS step B: musl's two x86 statements applied at ONE instance, every
premise closed but the source run. The W twin's X86WitUw.lean (row 830, green at bf-930) re-aimed at TWO regions.

usage: python3 -I tools/mk_wit_dn.py --probe OUT.lean     (the declared probe, NOT of record; OUT opened 'x')
       python3 -I tools/mk_wit_dn.py --promote GREEN_LOG [--outdir DIR]
         attempts/WitDnProbe.lean (green at GREEN_LOG) → DIR/Brownfield/S2B/X86WitDn.lean and the reds attempts/X86WitDnRedL.lean
         and attempts/X86WitDnRedS.lean (each ONE code line changed), printing each red's sites (RED-SITE file L:C).

The instance: S1b's D4 CONTENTS (GreenDnJ's `msgD4`, `destD4`, `endD4`, `srcD4`, `spaceD4`, read, never typed) at the addresses
step M measured (base 0x0C000000, dest 0x0D000000; PRICE ADDENDUM 1), `eTyDn en src space`, CodeDn's facts (row 854).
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
    print('mk_wit_dn: REFUSED, ' + msg, file=sys.stderr)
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


REN = [('layUw_vals', 'layDn_vals'), ('layUw_ok', 'layDn_ok'), ('liveUw_rng', 'liveDn_rng'), ('layUw', 'layDn'),
       ('wfUwu', 'wfDnu'), ('plUwu', 'plDnu'), ('clUwu', 'clDnu'), ('cpuUw', 'cpuDn'), ('memUw', 'memDn'),
       ('stubUw', 'stubDn'), ('CUw', 'CDn')]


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


def probe(out):
    msg, dest, en, src, space = d4()
    LB, LD, DV = len(msg), len(dest), dest[0]
    nz = [(i, b) for i, b in enumerate(msg) if b]
    P = '%d %d %d' % (en, src, space)
    L2 = '(lower2T Γdn (eTyDn %s) [])' % P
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
    mem += ''.join('    |>.writeN %s (%s) 8\n' % ('layDn.env0' if k == 0 else '(layDn.env0 + %d)' % (8 * k), w)
                   for k, w in enumerate(words))
    wm = ''.join('    | %d, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel\n' % k
                 for k in range(len(words)))
    rng = lambda nm, a, n: ('theorem %s : ∀ i, i < %d → 0x60000000 ≤ (VIRC.cellAddr (scaleLay %s) (BitVec.ofNat 64 i)).toNat ∧\n'
                            '    (VIRC.cellAddr (scaleLay %s) (BitVec.ofNat 64 i)).toNat ≤ 0x79000000 := by decide +kernel\n'
                            % (nm, n, a, a))
    rep = lambda nm, a, n: ('theorem %s : ∀ i, i < %d → memDn.readN (VIRC.cellAddr (scaleLay %s) (BitVec.ofNat 64 i)) 8 =\n'
                            '    scaleMem σd (VIRC.cellAddr (scaleLay %s) (BitVec.ofNat 64 i)) := by decide +kernel\n'
                            % (nm, n, a, a))
    app = lambda thm: ('  %s %s aBd aDd %d %d fBd (fun _ => %d) hB1Dn hSpDn hMsgDn bytesPreDn σd Store.empty hPDn dDn wfDnu plDnu\n'
                       '    clDnu hBRDn hDRDn (ilen := ilen15) (xbase := base0) (C := CDn) (p := PDn) (Ly := layDn) rfl rfl\n'
                       '    (fun _ => (by decide : 1 ≤ 15)) hbytesDn needMainLDn needTblLDn layDn_ok hcanonDn retcDn stubDn (cpu := cpuDn)\n'
                       '    driverCallDn rfl hliveDn\n' % (thm, P, LB, LD, DV))
    text = ('''/-
  STATUS-vir row 855 (PRICE-MUSL-DN-X86-WITNESS step B; declared probe, NOT of record; GENERATED by tools/mk_wit_dn.py --probe):
  musl v1.1.2 __dn_expand's two x86 statements at S1b's D4 CONTENTS at placed addresses: a TWO-region store (base %(LB)d bytes at
  %(AB)s, %(NZ)d nonzero; dest %(LD)d cells of %(DV)d at %(AD)s), the layout with four argument words in Γ₀'s order, the machine,
  and TWO applications, X1 `dn_x86j_value` and X2 `dn_x86j_out` at `eTyDn %(P)s` with CodeDn's facts. Only the source run stays
  open in each. W's X86WitUw form; its generic `region_setW` reused. Zero cells are not written: x86lean's memory reads 0 there.
''' % dict(LB=LB, AB=ABASE, NZ=len(nz), LD=LD, DV=DV, AD=ADEST, P=P) + TAG + '''-/
import Brownfield.S2B.CodeDn
import Brownfield.S2B.StoreUnion
import Brownfield.S2B.X86WitUw

namespace Brownfield.S2BDn
open Brownfield.S2BX Brownfield.STU Brownfield.BB Brownfield.BBD
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.DNV (B1 Bytes MsgLen SpaceOK)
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
theorem wfDn : σd.WF := wf_union wfBd wfDd aBDd

theorem plDn : Placed σd :=
  placed_union (placed_region rBd (by decide) (by decide)) (placed_region rDd (by decide) (by decide))

theorem clDn : CellsInR σd :=
  cells_union (cells_region rBd (fun a _ => by simp only [fBd, updW]; split_ifs <;> decide))
    (cells_region rDd (fun _ _ => by decide))

theorem wfDnu : Store.WF (σd ⊎ Store.empty) := by rw [union_empty]; exact wfDn
theorem plDnu : Placed (σd ⊎ Store.empty) := by rw [union_empty]; exact plDn
theorem clDnu : CellsInR (σd ⊎ Store.empty) := by rw [union_empty]; exact clDn
theorem dDn : Store.Disj σd Store.empty := disj_empty σd

theorem hPDn : (RegionAt aBd %(LB)d fBd ∗ RegionAt aDd %(LD)d (fun _ => %(DV)d)) σd :=
  sep_union (disj_of_apart wfBd wfDd aBDd) rBd rDd

theorem hBRDn : (σd ⊎ Store.empty).R.lookup aBd = some %(LB)d := by
  rw [union_empty]; exact lookupR_left (region_lookup rBd)
theorem hDRDn : (σd ⊎ Store.empty).R.lookup aDd = some %(LD)d := by
  rw [union_empty]; exact lookupR_right wfBd wfDd aBDd (region_lookup rDd)

theorem RDn_inv {p : Int} {n : Nat} (h : σd.R.lookup p = some n) : (p = aBd ∧ n = %(LB)d) ∨ (p = aDd ∧ n = %(LD)d) := by
  have h' : (σBd ⊎ σDd).R.lookup p = some n := h
  rcases lookupU h' with h1 | h1
  · exact Or.inl (region_inv rBd h1)
  · exact Or.inr (region_inv rDd h1)

/-! ### DnClaim's premises at this instance -/

theorem hB1Dn : B1 %(LB)d %(EN)d %(SRC)d := by decide
theorem hSpDn : SpaceOK %(LD)d %(SPACE)d := by decide
theorem hMsgDn : MsgLen %(EN)d := by decide
theorem bytesPreDn : Bytes aBd %(LB)d fBd := DNV.bytes_of_nat _ _ _ (by decide)

/-! ### The layout: four argument words, live = σd's cells -/

''' % dict(LB=LB, LD=LD, DV=DV, AB=ABASE, AD=ADEST, NZ=len(nz), P=P, FB=fB, SB=sB, RB=rB, EN=en, SRC=src, SPACE=space)
            + lay + rng('rngBDn', 'aBd', LB) + rng('rngDDn', 'aDd', LD) + '''
/-- Every live cell lies in [0x60000000, 0x79000000]: above the env, stack, buffer and control block. -/
theorem liveDn_rng {c : W} (h : layDn.live c) : 0x60000000 ≤ c.toNat ∧ c.toNat ≤ 0x79000000 := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := h
  rw [union_empty] at hp
  rcases RDn_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rngBDn i hi
  · exact rngDDn i hi

''' + layok + '''/-! ### The machine: the driver's words, the nonzero live cells, the four argument words in Γ₀'s order -/

def memDn : X86.Mem :=
  X86.Mem.empty.writeN layDn.rsp0 layDn.ret0 8
    |>.writeN (layDn.cb + 16) layDn.envLo 8
    |>.writeN (layDn.cb + 24) layDn.stkLo 8
''' + mem + '\n' + cpu + rep('repBDn', 'aBd', LB) + rep('repDDn', 'aDd', LD) + '''
theorem driverCallDn :
    S3.DriverCall layDn [%(WORDS)s] (scaleMem (σd ⊎ Store.empty)) cpuDn where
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
    rcases RDn_inv hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact repBDn i hi
    · exact repDDn i hi
  words := by
    intro j hj
    match j, hj with
%(WM)s    | n + %(NW)d, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by decide
  stk := by decide

theorem hliveDn : ∀ a, VIRBridge.Live (σd ⊎ Store.empty) scaleLay a → layDn.live a := fun _ h => h
theorem retcDn : X86.canonical layDn.ret0 = true := by decide

''' % dict(WORDS=', '.join(words), WM=wm, NW=len(words)) + stub + '''theorem needMainLDn : S3.needW %(L2)s.1 ≤ layDn.bufN := Nat.le_trans needMainDn (by decide)
theorem needTblLDn : ∀ x ∈ %(L2)s.2, S3.needW x.2 ≤ layDn.bufN :=
  fun x hx => Nat.le_trans (needTblDn x hx) (by decide)

/-! ### The two statements at this instance: every premise closed but the source run -/

/-- **dn_x86j_value (X1) at D4's contents**: only the source run stays a hypothesis. -/
def dn_x86j_value_d4 :=
''' % dict(L2=L2) + app('dn_x86j_value') + '''
/-- **dn_x86j_out (X2) at the same instance**: the same premises, the same arguments. -/
def dn_x86j_out_d4 :=
''' + app('dn_x86j_out') + '''
end Brownfield.S2BDn

#check @Brownfield.S2BDn.dn_x86j_value_d4
#check @Brownfield.S2BDn.dn_x86j_out_d4
#print axioms Brownfield.S2BDn.wfDn
#print axioms Brownfield.S2BDn.bytesPreDn
#print axioms Brownfield.S2BDn.layDn_ok
#print axioms Brownfield.S2BDn.driverCallDn
#print axioms Brownfield.S2BDn.dn_x86j_value_d4
#print axioms Brownfield.S2BDn.dn_x86j_out_d4
''')
    # STATUS-vir row 879: a literal joined by `+` to a `'''…''' % dict(…)` is NOT formatted (`%` binds first); the header
    # shipped `%(LB)d`-style placeholders that way from row 855 to row 879. Refuse any that survive.
    if re.search(r'%\([A-Za-z0-9_]+\)[ds]', text):
        refuse('an unformatted %%(NAME)d/s placeholder survives: %r' % re.search(r'.*%\([A-Za-z0-9_]+\)[ds].*', text).group(0)[:100])
    if os.path.exists(out):
        refuse('%s exists' % out)
    with open(out, 'x', encoding='utf-8') as f:
        f.write(text)
    print('wrote %s: %d lines; base %d bytes (%d nonzero) at %s, dest %d cells of %d at %s; eTyDn %s; machine cells %d, words %d' %
          (out, text.count('\n'), LB, len(nz), ABASE, LD, DV, ADEST, P, len(cells), len(words)))


PROBE_TAG = 'declared probe, NOT of record; GENERATED by tools/mk_wit_dn.py --probe'


def col_of(lines, ln, needle):
    """1-based line ln's 0-based codepoint column of needle (once on that line)."""
    s = lines[ln - 1]
    if s.count(needle) != 1:
        refuse('%r occurs %d times on line %d' % (needle, s.count(needle), ln))
    return s.index(needle)


def promote(green_log, outdir):
    """--promote: attempts/WitDnProbe.lean (green at GREEN_LOG) → Brownfield/S2B/X86WitDn.lean and two reds, each ONE code line
    changed (and the header). RED L (the layout's): env0 one word higher, so the four words end past envTop (W's RED L).
    RED S (the instance's dest premise): `SpaceOK Ld space` claimed at space + 1, so its `decide` fails AND each of the two
    applications, which pass it at the instance's space, mismatches (three errors)."""
    if 'saltbuild EXIT=0' not in read(green_log):
        refuse('%s did not read EXIT=0' % green_log)
    src = read('attempts/WitDnProbe.lean')
    gl = os.path.basename(green_log)[:-len('.log')]
    lib = once(src, PROBE_TAG, 'GENERATED by tools/mk_wit_dn.py --promote from attempts/WitDnProbe.lean, green at %s; do not '
               'edit' % gl)
    _, dest, _, _, space = d4()
    red_l = once(lib, '  env0 := 0x1000FFE0\n', '  env0 := 0x1000FFE8\n')
    red_l = once(red_l, 'GENERATED by tools/mk_wit_dn.py --promote', 'RED L, GENERATED by tools/mk_wit_dn.py --promote: ONE '
                 'change, env0 one word higher, so the four words end past envTop;')
    sp_old = 'theorem hSpDn : SpaceOK %d %d := by decide\n' % (len(dest), space)
    red_s = once(lib, sp_old, 'theorem hSpDn : SpaceOK %d %d := by decide\n' % (len(dest), space + 1))
    red_s = once(red_s, 'GENERATED by tools/mk_wit_dn.py --promote', 'RED S, GENERATED by tools/mk_wit_dn.py --promote: ONE '
                 'change, SpaceOK claimed at space + 1 (dest holds space cells);')
    outs = [('Brownfield/S2B/X86WitDn.lean', lib), ('attempts/X86WitDnRedL.lean', red_l), ('attempts/X86WitDnRedS.lean', red_s)]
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
    print('RED-SITE attempts/X86WitDnRedL.lean %d:%d (driverCallDn\'s hi, its decide)' % (hl[0], col_of(ls, hl[0], 'decide')))
    ls = red_s.split('\n')
    k = [n + 1 for n, l in enumerate(ls) if l.startswith('theorem hSpDn ')]
    print('RED-SITE attempts/X86WitDnRedS.lean %d:%d (hSpDn\'s decide)' % (k[0], col_of(ls, k[0], 'decide')))
    apps = [n + 1 for n, l in enumerate(ls) if l.startswith('  dn_x86j_') and ' hSpDn ' in l]
    if len(apps) != 2:
        refuse('RED S: %d application lines naming hSpDn' % len(apps))
    for n in apps:
        print('RED-SITE attempts/X86WitDnRedS.lean %d:%d (hSpDn in an application)' % (n, col_of(ls, n, ' hSpDn ') + 1))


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
