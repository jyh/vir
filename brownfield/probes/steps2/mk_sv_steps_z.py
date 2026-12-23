#!/usr/bin/env python3
"""STATUS-vir row 1012 (PREDICTIONS-STEPS-STRLCPY-Z): write Brownfield/S2B/X86SvStepsZ.lean (the 16 claims of StepsCheckZ, the
checker's acceptance, the start, the word-level bound, the x86 theorem in L) and Brownfield/S2B/X86SvStepsZCtl.lean (the controls
ZX0 to ZX8) FROM probes/steps2/strlcpy_z_claims.out. Nothing is typed here that the .out holds: the claims, the main code's price,
its word count, the places of label 0's src and dst words in the main code, the rates, each control's change and its refused
labels are read from it.
usage (from brownfield/): python3 -I -B probes/steps2/mk_sv_steps_z.py probes/steps2/strlcpy_z_claims.out
"""
import re, sys

M64 = 2 ** 64
OUT1 = 'Brownfield/S2B/X86SvStepsZ.lean'
OUT2 = 'Brownfield/S2B/X86SvStepsZCtl.lean'
CIDS = ['ZX0', 'ZX1', 'ZX2', 'ZX3', 'ZX4', 'ZX5', 'ZX6', 'ZX7', 'ZX8']

def parse(path):
    out = open(path, encoding='utf-8').read()
    m = re.search(r'^main: price (\d+), (\d+) words: (.*)$', out, re.M)
    price, nwords, words = int(m.group(1)), int(m.group(2)), dict(w.split(':', 1) for w in m.group(3).split())
    tbl = []
    for ln in out.split('claims table for Lean')[1].splitlines()[1:]:
        g = re.match(r'\s+(\d+): (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (true|false), (-?\d+), (\d+), (\d+), (\d+), '
                     r'(\d+), (\d+), (\d+), (\d+)$', ln)
        if not g:
            break
        k, px, pi, pl, pb, pdb, pdl, zi, zx, a, rx, rz, xl, xh, zl, zh = g.groups()
        assert int(k) == len(tbl), (k, len(tbl))
        tbl.append(dict(px=int(px), pi=int(pi), pl=int(pl), pb=int(pb), pdb=int(pdb), pdl=int(pdl), zi=zi == 'true',
                        zx=int(zx), a=int(a), rx=int(rx), rz=int(rz), xl=int(xl), xh=int(xh), zl=int(zl), zh=int(zh)))
    ctl = {}
    for cid in CIDS:
        line = [l for l in out.splitlines() if l.startswith(cid + ' ')][0]
        what, fails = line[len(cid) + 1:].split(': fails at ')
        ctl[cid] = (what, [int(x) for x in re.findall(r'\d+', fails)])
    r = re.search(r'^rates: rz = loop B trip = (\d+); rx = loop A trip - loop B trip = \d+ - \d+ = (\d+)$', out, re.M)
    wb = re.search(r'^word program: \d+ \+ \d+ \+ \d+ dsize \+ \d+ \(L \+ 1\) = (\d+) \+ \d+ dsize \+ \d+ L; machine \(\+3\): (\d+) ', out, re.M)
    return price, nwords, words, tbl, ctl, int(r.group(1)), int(r.group(2)), int(wb.group(1)), int(wb.group(2))

def num(v):
    return '2 ^ 64' if v == M64 else str(v)

def ent(e):
    return (f"⟨{e['px']}, {e['pi']}, {e['pl']}, {e['pb']}, {e['pdb']}, {e['pdl']}, {'true' if e['zi'] else 'false'}, "
            f"{num(e['zx'])}, {e['a']}, {e['rx']}, {e['rz']}, ⟨{num(e['xl'])}, {num(e['xh'])}, {num(e['zl'])}, {num(e['zh'])}⟩⟩")

def table(name, T, doc):
    rows = [ent(e) for e in T]
    body = ',\n    '.join(', '.join(rows[i:i + 2]) for i in range(0, len(rows), 2))
    return f"/-- {doc} -/\ndef {name} : List NSZ.EntZ :=\n  [{body}]\n"

def control(cid, what, T, nwords):
    """the control's table and parameters, from its own text in the .out"""
    T2 = [dict(e) for e in T]
    ztest, zknown = 'true', 'true'
    if m := re.fullmatch(r'rz (\d+) -> (\d+) at every label', what):
        for e in T2:
            e['rz'] = int(m.group(2))
    elif what == 'the rules without Z-TEST':
        ztest = 'false'
    elif what == 'the rules without Z-KNOWN':
        zknown = 'false'
    elif m := re.fullmatch(r"the src base word is dst's \(pb (\d+) -> (\d+)\) at every label", what):
        for e in T2:
            assert e['pb'] == int(m.group(1)); e['pb'] = int(m.group(2))
    elif m := re.fullmatch(r"the dst words are src's \(pdb, pdl (\d+), (\d+) -> (\d+), (\d+)\) at every label", what):
        for e in T2:
            assert (e['pdb'], e['pdl']) == (int(m.group(1)), int(m.group(2)))
            e['pdb'], e['pdl'] = int(m.group(3)), int(m.group(4))
    elif m := re.fullmatch(r'label (\d+) never assumes ZP \(zx (-?\d+) -> (-?\d+)\)', what):
        e = T2[int(m.group(1))]; assert e['zx'] == int(m.group(2)); e['zx'] = int(m.group(3))
    elif m := re.fullmatch(r"label (\d+)'s box is every x \(x lo (\d+) -> (\d+)\)", what):
        e = T2[int(m.group(1))]; assert e['xl'] == int(m.group(2)); e['xl'] = int(m.group(3))
    elif m := re.fullmatch(r"the a of loop B's labels \[([\d, ]+)\] one less each", what):
        for k in [int(x) for x in m.group(1).split(', ')]:
            T2[k]['a'] -= 1
    elif m := re.fullmatch(r'rz (\d+) -> (\d+) at labels \[([\d, ]+)\]', what):
        for k in [int(x) for x in m.group(3).split(', ')]:
            assert T2[k]['rz'] == int(m.group(1)); T2[k]['rz'] = int(m.group(2))
    else:
        raise SystemExit(f'{cid}: an unknown control text {what!r}')
    return T2, f'⟨1, 0, {nwords}, svTZ_{cid.lower()}, true, {ztest}, {zknown}⟩'

def main():
    price, nwords, words, T, ctl, rz, rx, Aword, Amach = parse(sys.argv[1])
    e0 = T[0]
    assert e0['zi'], 'label 0 must have no index word (D-ZERO)'
    def mainword(k):
        m = re.fullmatch(r'w1(\d\d)', words[str(k)])
        return int(m.group(1))
    lb, lj, ldb, ldl = mainword(e0['pb']), mainword(e0['pl']), mainword(e0['pdb']), mainword(e0['pdl'])
    n0 = len({v for v in words.values() if re.fullmatch(r'w1\d\d', v)})
    assert re.fullmatch(r'\d+', words[str(e0['px'])]), 'label 0 x must be a constant of the program (dsize)'
    assert Aword == price + e0['a'] + e0['rz'] and Amach == Aword + 3, (Aword, Amach, price, e0)
    hdr = f"""/-
  GENERATED by probes/steps2/mk_sv_steps_z.py from probes/steps2/strlcpy_z_claims.out (STATUS-vir row 1012,
  PREDICTIONS-STEPS-STRLCPY-Z). Do not edit; regenerate. HOW SOON the compiled strlcpy returns its value, in L, the index of src's
  first zero: within `{Amach} + {e0['rx']} * dsize + {e0['rz']} * L` steps of the x86 model the machine holds the value strlcpy
  returns. The bound says nothing of the bytes strlcpy writes into dst (row 1019, after row 1017's F1). The premises are those of
  `strlcpy_x86_reaches`; none is added.
  - `svTZ`: a claim for each of the dispatcher's {len(T)} labels (StepsCheckZ.lean): x is dsize at label 0 and nleft (word {T[1]['px']})
    after; Z counts the src cells left to scan, the zero's included (index word {T[1]['pi']}, src words {e0['pb']} and {e0['pl']}, dst
    words {e0['pdb']} and {e0['pdl']}); zx is where a claim assumes the zero is ahead.
  - `sv_labelsZ`: the checker accepts them; the kernel evaluates it on the compiled code, with dsize left a variable.
  - `strlcpy_x86_steps_z`: the start's Z is L + 1, its memory facts from `SvZeroStart.lean`.
-/
"""
    f1 = hdr + f"""import Brownfield.StepsCheckZ
import Brownfield.S2B.X86SvSteps
import Brownfield.S2B.SvZeroStart

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)

{table('svTZ', T, 'The claims, label by label (strlcpy_z_claims.out): x, index, src length and base, dst base and length words, D-ZERO, zx, a, the two rates, the box of (x, Z).')}
/-- One function in the table, the dispatcher, with {nwords} words of argument; every arm on. -/
def svPZ : NSZ.ParZ := ⟨1, 0, {nwords}, svTZ, true, true, true⟩

set_option maxRecDepth 200000 in
theorem sv_lenZ (dsize : Int) : (lower2T Γs (eTyS dsize) []).2.length = svPZ.nt := by by_kernel

set_option maxRecDepth 200000 in
theorem sv_bodyZ (dsize : Int) : (lower2T Γs (eTyS dsize) []).2[svPZ.idx]? = some (true, svWBody dsize) := by by_kernel

set_option maxRecDepth 200000 in
/-- The checker accepts all {len(T)} claims. -/
theorem sv_labelsZ (dsize : Int) : NSZ.labelsZ svPZ (svWBody dsize) svPZ.T 0 = true := by by_kernel

set_option maxRecDepth 200000 in
/-- The main code goes to label 0 at a price of {price}, with dsize as x, its words {lb} and {lj} as the src cap, {ldb} and {ldl} as dst's. -/
theorem sv_startZ (dsize : Int) :
    NSZ.startZ svPZ (lower2T Γs (eTyS dsize) []).1 {n0} {lb} {lj} {ldb} {ldl} = some ({price}, 0, BitVec.ofInt 64 dsize) := by by_kernel

/-- Every run of the word program from a memory with the zero Z - 1 cells into src costs at most
    {price + e0['a']} + {e0['rx']} * dsize + {e0['rz']} * Z. -/
theorem sv_cheapZ (dsize : Int) (ρ₀ : List W) (hn : ρ₀.length = {n0}) (m : WMem) (Z : Nat) (hZ64 : Z ≤ 2 ^ 64)
    (hZ : NSZ.ZP m ⟨BitVec.ofInt 64 dsize, 0, ρ₀[{lj}]?.getD 0, ρ₀[{lb}]?.getD 0, ρ₀[{ldb}]?.getD 0, ρ₀[{ldl}]?.getD 0, Z⟩) :
    NS.Cheap (lower2T Γs (eTyS dsize) []).2
      ({price + e0['a']} + {e0['rx']} * (BitVec.ofInt 64 dsize).toNat + {e0['rz']} * Z)
      (.run (lower2T Γs (eTyS dsize) []).1 ρ₀ [], m) := by
  have h := NSZ.cheap_mainZ (sv_lenZ dsize) (sv_bodyZ dsize) (sv_labelsZ dsize) (sv_startZ dsize) (e := {ent(e0)}) rfl hn Z m
    ⟨Nat.zero_le _, Nat.le_of_lt (BitVec.ofInt 64 dsize).isLt, Nat.zero_le _, hZ64⟩ (fun _ => hZ)
  intro n W₁ hr
  obtain ⟨t, h1, h2⟩ := h n W₁ hr
  exact ⟨t, by simp only at h1; omega, h2⟩

/-- The start's ZP, from `strlcpy_x86_reaches`'s premises: Z = L + 1, index 0, the src cap (scaleLay s, Ls), dst's (scaleLay d, Ld). -/
theorem sv_startZP (d s : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int)
    (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0)
    (σ σf : Store) (hP : (RegionAt s Ls fs ∗ RegionAt d Ld fd) σ)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hsR : (σ ⊎ σf).R.lookup s = some Ls) (hdR : (σ ⊎ σf).R.lookup d = some Ld) (x : W) :
    NSZ.ZP (scaleMem (σ ⊎ σf)) ⟨x, 0, BitVec.ofNat 64 Ls, scaleLay s, scaleLay d, BitVec.ofNat 64 Ld, L.toNat + 1⟩ := by
  have hLsB : Ls ≤ 2 ^ 60 := by have := hpl s Ls hsR; omega
  have h0 : (0 : W).toInt = 0 := by decide
  have hzc : (NSZ.LP.mk x 0 (BitVec.ofNat 64 Ls) (scaleLay s) (scaleLay d) (BitVec.ofNat 64 Ld) (L.toNat + 1)).zi = L := by
    show (0 : W).toInt + (((L.toNat + 1 : Nat) : Int) - 1) = L
    rw [h0]; omega
  have hLs : (BitVec.ofNat 64 Ls).toInt = Ls := by
    rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨Nat.le_add_left 1 L.toNat, ?_, ?_, ?_, ?_⟩
  · rw [hzc]; exact hL0
  · rw [hzc, hLs]; exact hLL
  · rw [hzc]
    show BitVec.ofInt 8 (scaleMem (σ ⊎ σf) (cellAddr (scaleLay s) (BitVec.ofInt 64 L))).toInt = 0
    rw [S2BZ.sv_zero_word hP hw hpl hcl hsR hL0 hLL, S2BZ.ofInt8_ofInt64]; exact hLz
  · rw [hzc]
    exact S2BZ.sv_zero_disj hP hw hpl hcl hsR hdR hL0 hLL
"""
    f1 += top_theorem(Amach, e0, rx, rz) + '\nend Brownfield.S2BX\n\n'
    f1 += ''.join(f'#print axioms Brownfield.S2BX.{n}\n' for n in
                  ('sv_labelsZ', 'sv_startZ', 'sv_cheapZ', 'sv_startZP', 'strlcpy_x86_steps_z'))
    f2 = f"""/-
  GENERATED by probes/steps2/mk_sv_steps_z.py from probes/steps2/strlcpy_z_claims.out (STATUS-vir row 1012,
  PREDICTIONS-STEPS-STRLCPY-Z). Do not edit; regenerate. The controls, named before they were run, each evaluated label by label so
  that a red names its labels (the a of every claim kept unless the control changes it): {'; '.join(f'{c} {ctl[c][0]}' for c in CIDS)}.
-/
import Brownfield.S2B.X86SvStepsZ

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS

"""
    for cid in CIDS:
        what, fails = ctl[cid]
        T2, P2 = control(cid, what, T, nwords)
        f2 += table(f'svTZ_{cid.lower()}', T2, f'{cid}: {what}.') + '\n'
        f2 += (f"set_option maxRecDepth 200000 in\n/-- {cid}, {what} (predicted, strlcpy_z_claims.out: {fails}). -/\n"
               f"theorem sv_{cid.lower()} (dsize : Int) : NSZ.refusedZ {P2} (svWBody dsize) svTZ_{cid.lower()} 0 = {fails} := "
               f"by by_kernel\n\n")
    f2 += 'end Brownfield.S2BX\n'
    for path, text in ((OUT1, f1), (OUT2, f2)):
        with open(path, 'w', encoding='utf-8') as f:
            f.write(text)
        print('wrote', path, len(text.splitlines()), 'lines')

def top_theorem(Amach, e0, rx, rz):
    """row 1009's `strlcpy_x86_steps`, spliced: its premises verbatim, the bound in L, the cost from sv_cheapZ at Z = L + 1"""
    old = open('Brownfield/S2B/X86SvSteps.lean', encoding='utf-8').read()
    i = old.index('/-- **strlcpy_x86_steps.**')
    j = old.index('\nend Brownfield.S2BX', i)
    t = old[i:j]
    m = re.search(r'mm ≤ (\d+) \+ (\d+) \* dsize\.toNat \+ (\d+) \* Ls ∧', t)
    assert m and int(m.group(2)) == rx and int(m.group(3)) == rz, m
    reps = [
        (t[:t.index('theorem strlcpy_x86_steps (')],
         f"/-- **strlcpy_x86_steps_z.** On the premises of `strlcpy_x86_reaches`, the compiled strlcpy reaches, after at most\n"
         f"    {Amach} + {rx} * dsize + {rz} * L steps of the x86 model, L the index of src's first zero, a state that holds the value\n"
         f"    it returns. It says nothing of the machine's memory besides. -/\n"),
        ('theorem strlcpy_x86_steps (', 'theorem strlcpy_x86_steps_z ('),
        (m.group(0), f'mm ≤ {Amach} + {rx} * dsize.toNat + {rz} * L.toNat ∧'),
        ('  obtain ⟨t, ht, hcost⟩ := sv_cheap dsize [scaleLay s, BitVec.ofNat 64 Ls, scaleLay d, BitVec.ofNat 64 Ld] rfl _ _ _ hrun\n',
         '  obtain ⟨t, ht, hcost⟩ := sv_cheapZ dsize [scaleLay s, BitVec.ofNat 64 Ls, scaleLay d, BitVec.ofNat 64 Ld] rfl _\n'
         '    (L.toNat + 1) (by omega) (sv_startZP d s Ls Ld fs fd L hL0 hLL hLz σ σf hP hw hpl hcl hsR hdR _) _ _ hrun\n'),
        (t[t.index('  have hdL : '):t.index('  rcases NS.s3_refines_n')], ''),
        (f'    have := Nat.mul_le_mul_left {rz} hdL\n', ''),
    ]
    for a, b in reps:
        assert t.count(a) == 1, (t.count(a), a[:80])
        t = t.replace(a, b)
    return t

if __name__ == '__main__':
    main()
