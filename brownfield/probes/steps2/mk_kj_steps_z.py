#!/usr/bin/env python3
"""STATUS-vir row 1024 (PREDICTIONS-STEPS-CARES-Z, pinned at 2d70fba1; addendum 1 at ec30185e): mk_sv_steps_z.py (row 1012) for
c-ares's hardened count. Writes Brownfield/S2B/X86KjStepsZ.lean (the 11 claims of StepsCheckZK, the checker's acceptance, the start,
the word-level bound in Z, the start's ZP, the x86 theorem in z, the NZ6 comparison) and Brownfield/S2B/X86KjStepsZCtl.lean (the
controls CZ1 to CZ6). Read, never typed here: the claims, the bound's terms and each control's change and refused labels from
probes/steps2/cares_zk_claims.out; the main code's word count, its price, its words' places and the dispatcher's word count from
Brownfield/S2B/X86KjSteps.lean (`kj_start`, the DriverCall list, `kjPL`); row 1020's bound and the top theorem's text from the same
file (the premises are copied, never retyped).
usage (from brownfield/): python3 -I -B probes/steps2/mk_kj_steps_z.py probes/steps2/cares_zk_claims.out
Modes (rows 1029 and 1030, PREDICTIONS-STEPS-CARES-PA-Z): `plain` (row 1021's term, X86KvSteps.lean) and `a1` (row 1022's agent
A1 term, X86KA1jSteps.lean), as the first argument:
       python3 -I -B probes/steps2/mk_kj_steps_z.py plain probes/steps2/cares_plain_zk_claims.out
       python3 -I -B probes/steps2/mk_kj_steps_z.py a1 probes/steps2/cares_a1_zk_claims.out
The template is c-ares's (the default mode, whose output is unchanged); for another mode its names are replaced by that mode's
(`sub`), each replacement asserted to occur, and no c-ares name left; the top theorem is spliced from the mode's own file.
"""
import os, re, sys

M64 = 2 ** 64
MODES = {
    'cares': dict(p='kj', G='Γkj', ty='eTyKj', old='X86KjSteps', out='X86KjStepsZ', steps='cares_count_x86j_steps', row='1024',
                  pin='PREDICTIONS-STEPS-CARES-Z', what="c-ares 1.11.0's compiled count", cmp='cares_steps_z', oldrow='1020',
                  ids=('NZ5', 'NZ6')),
    'plain': dict(p='kv', G='Γk', ty='eTyK', old='X86KvSteps', out='X86KvStepsZ', steps='cares_count_x86_steps', row='1029',
                  pin='PREDICTIONS-STEPS-CARES-PA-Z', what="c-ares 1.11.0's count, compiled from its plain term,",
                  cmp='cares_plain_steps_z', oldrow='1021', ids=('PZ5', 'PZ6')),
    'a1': dict(p='ka1j', G='Γka1j', ty='eTyKA1j', old='X86KA1jSteps', out='X86KA1jStepsZ', steps='cares_count_a1_x86j_steps',
               row='1030', pin='PREDICTIONS-STEPS-CARES-PA-Z', what="agent A1's text of c-ares 1.11.0's count, compiled,",
               cmp='cares_a1_steps_z', oldrow='1022', ids=('AZ5', 'AZ6')),
}
ARGS = sys.argv[1:]
MODE = ARGS.pop(0) if ARGS and ARGS[0] in MODES else 'cares'
M = MODES[MODE]
CLAIMS = ARGS[0]
OUT1 = f"Brownfield/S2B/{M['out']}.lean"
OUT2 = f"Brownfield/S2B/{M['out']}Ctl.lean"
OLD = f"Brownfield/S2B/{M['old']}.lean"
CIDS = ['CZ1', 'CZ2', 'CZ3', 'CZ4', 'CZ5', 'CZ6']
NUM = r'(2 \^ 64|-?\d+)'


def val(s):
    return M64 if s == '2 ^ 64' else int(s)


def parse(path):
    out = open(path, encoding='utf-8').read()
    tbl = []
    for ln in out.split('claims table for Lean')[1].splitlines()[1:]:
        g = re.match(r'\s+(\d+): ' + ', '.join([r'(\d+)'] * 6) + r', (true|false), ' + ', '.join([NUM] * 8) + '$', ln)
        if not g:
            break
        k, px, pi, pl, pb, pdb, pdl, zi, zx, a, rx, rz, xl, xh, zl, zh = g.groups()
        assert int(k) == len(tbl), (k, len(tbl))
        tbl.append(dict(px=int(px), pi=int(pi), pl=int(pl), pb=int(pb), pdb=int(pdb), pdl=int(pdl), zi=zi == 'true',
                        zx=val(zx), a=val(a), rx=val(rx), rz=val(rz), xl=val(xl), xh=val(xh), zl=val(zl), zh=val(zh)))
    # the read of row 1024, F6: the table must have one row per label of the .out's own a-list (a malformed row stops the loop)
    alist = re.search(r'^cares_zk_claims\.py on \S+: rz \d+, a \{([^}]*)\}$', out, re.M).group(1).split(', ')
    assert len(tbl) == len(alist) and [int(x.split(':')[0]) for x in alist] == list(range(len(tbl))), (len(tbl), alist)
    ctl = {}
    for cid in CIDS:
        line = [l for l in out.splitlines() if l.startswith(cid + ' ')]
        assert len(line) == 1, (cid, line)
        what, fails = line[0][len(cid) + 1:].split(': refuses ')
        ctl[cid] = (what, [int(x) for x in re.findall(r'\d+', fails)])
    b = re.search(r'^BOUND word program (\d+) \+ (\d+) \+ (\d+) \(z \+ 1\) = (\d+) \+ (\d+) z; machine \(\+3, [^)]*\): (\d+) \+ (\d+) z$',
                  out, re.M)
    bound = [int(x) for x in b.groups()]
    return tbl, ctl, bound


def num(v):
    return '2 ^ 64' if v == M64 else str(v)


def ent(e):
    return (f"⟨{e['px']}, {e['pi']}, {e['pl']}, {e['pb']}, {e['pdb']}, {e['pdl']}, {'true' if e['zi'] else 'false'}, "
            f"{num(e['zx'])}, {e['a']}, {e['rx']}, {e['rz']}, ⟨{num(e['xl'])}, {num(e['xh'])}, {num(e['zl'])}, {num(e['zh'])}⟩⟩")


def table(name, T, doc):
    rows = [ent(e) for e in T]
    body = ',\n    '.join(', '.join(rows[i:i + 2]) for i in range(0, len(rows), 2))
    return f"/-- {doc} -/\ndef {name} : List NSZK.EntZ :=\n  [{body}]\n"


def control(cid, what, T, n):
    """the control's table and parameters, from its own text in the .out"""
    T2 = [dict(e) for e in T]
    ztest, zknown = 'true', 'true'
    if m := re.fullmatch(r'rz (\d+) -> (\d+) at labels \[([\d, ]+)\]', what):
        for k in [int(x) for x in m.group(3).split(', ')]:
            assert T2[k]['rz'] == int(m.group(1)), (cid, k); T2[k]['rz'] = int(m.group(2))
    elif what == 'Z-TEST off':
        ztest = 'false'
    elif what == 'Z-KNOWN off':
        zknown = 'false'
    elif m := re.fullmatch(r"label (\d+)'s z low (\d+) -> (\d+)", what):
        e = T2[int(m.group(1))]; assert e['zl'] == int(m.group(2)), (cid, e); e['zl'] = int(m.group(3))
    elif m := re.fullmatch(r"label (\d+)'s a one less", what):
        T2[int(m.group(1))]['a'] -= 1
    else:
        raise SystemExit(f'{cid}: an unknown control text {what!r}')
    return T2, f'⟨1, 0, {n}, kjTZ_{cid.lower()}, true, {ztest}, {zknown}⟩'


def sub(text):
    """c-ares's names in the template replaced by the mode's; each replaced name must occur, and no c-ares name may remain"""
    if MODE == 'cares':
        return text
    P = M['p']
    pairs = [('kjTZ', P + 'TZ'), ('kjPZ', P + 'PZ'), ('kj_lenZ', P + '_lenZ'), ('kj_bodyZ', P + '_bodyZ'),
             ('kj_labelsZ', P + '_labelsZ'), ('kj_startZ', P + '_startZ'), ('kj_cheapZ', P + '_cheapZ'), ('kjWBody', P + 'WBody'),
             ('kj_cz', P + '_cz'), ('Γkj', M['G']), ('eTyKj', M['ty']), ('X86KjSteps', M['old']),
             ('cares_count_x86j_steps', M['steps']), ('cares_steps_z', M['cmp']), ('STATUS-vir row 1024', 'STATUS-vir row ' + M['row']),
             ('PREDICTIONS-STEPS-CARES-Z', M['pin']), ("c-ares 1.11.0's compiled count", M['what']),
             ("row 1020's", f"row {M['oldrow']}'s"), ('NZ5', M['ids'][0]), ('NZ6', M['ids'][1]),
             ('cares_zk_claims.out', os.path.basename(CLAIMS))]
    for a, _ in pairs:
        assert a in text, (MODE, 'a name to replace does not occur', a)
    for a, b in pairs:
        text = text.replace(a, b)
    for a, _ in pairs:
        assert a not in text, (MODE, 'a c-ares name is left', a)
    return text


def main():
    T, ctl, (price, a0, rz, Aword, rz2, Amach, rz3) = parse(CLAIMS)
    old = open(OLD, encoding='utf-8').read()
    st = re.search(rf"NSL\.startL {M['p']}PL \(lower2T {M['G']} {M['ty']} \[\]\)\.1 (\d+) (\d+) = some \((\d+), 0, 0\)", old)
    n0, lj, oprice = int(st.group(1)), int(st.group(2)), int(st.group(3))
    n = int(re.search(rf"def {M['p']}PL : NSL\.ParL := ⟨1, 0, (\d+), {M['p']}TL, true, true⟩", old).group(1))
    opens = re.search(r'\nnamespace Brownfield\.S2BX\n((?:open [^\n]*\n)+)', old).group(1)
    drv = re.search(r'S3\.DriverCall Ly \[([^\]]*)\]', old).group(1).split(', ')
    lb = drv.index('scaleLay name')
    ob = re.search(r'mm ≤ (\d+) \+ (\d+) \* Ln ∧', old)
    oA, orz = int(ob.group(1)), int(ob.group(2))
    e0 = T[0]
    ldb, ldl = n0, n0 + 1
    # the facts the theorems below rest on, each checked against the files it is read from
    assert len(drv) == n0 and drv.index('BitVec.ofNat 64 Ln') == lj, (drv, n0, lj)
    assert price == oprice and a0 == e0['a'] and rz == rz2 == rz3 == e0['rz'] == orz, (price, oprice, a0, rz, orz)
    assert Aword == price + a0 + rz and Amach == Aword + 3, (Aword, Amach)
    assert e0['zi'] and e0['rx'] == 0 and e0['px'] < n and e0['xl'] == 0 and e0['zl'] == 0 and e0['zh'] == M64, e0
    assert all(e['pdb'] >= n and e['pdl'] >= n for e in T), 'no dst: every dst position past the words'
    slack = oA + orz - Amach   # NZ6: the bound in z at z = Ln - 1 is this far below row 1020's
    assert slack >= 0, slack
    hdr = f"""/-
  GENERATED by probes/steps2/mk_kj_steps_z.py from probes/steps2/cares_zk_claims.out (STATUS-vir row 1024,
  PREDICTIONS-STEPS-CARES-Z). Do not edit; regenerate. HOW SOON c-ares 1.11.0's compiled count returns its value, in z, the index
  of name's first zero byte: within `{Amach} + {rz} * z` steps of the x86 model the machine holds the value the count returns. The
  bound says nothing of the machine's memory besides. The premises are those of `cares_count_x86j_steps` (copied as text); none
  is added.
  - `kjTZ`: a claim for each of the dispatcher's {len(T)} labels (StepsCheckZK.lean): x is word {e0['px']} (the main code passes 0);
    Z counts name's cells left to scan, the zero's included (index word {T[1]['pi']}, none at label 0; name's base and length words
    {e0['pb']} and {e0['pl']}); no dst (dst positions {e0['pdb']} and {e0['pdl']}, past the {n} words); zx is where a claim assumes the
    zero is ahead.
  - `kj_labelsZ`: the checker accepts them; the kernel evaluates it on the compiled code (the term has no parameters).
  - `cares_count_x86j_steps_z`: the start's Z is z + 1, its memory fact from `KjZeroStart.lean`.
  - `cares_steps_z_le`: the bound in z is never above row 1020's in Ln, and is {slack} below it at z = Ln - 1.
-/
"""
    f1 = hdr + f"""import Brownfield.StepsCheckZK
import Brownfield.S2B.X86KjSteps
import Brownfield.S2B.KjZeroStart

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)
open Brownfield.CK (cntK)

{table('kjTZ', T, 'The claims, label by label (cares_zk_claims.out): x, index, length and base words, dst base and length positions, D-ZERO, zx, a, the two rates, the box of (x, Z).')}
/-- One function in the table, the dispatcher, with {n} words of argument; every arm on. -/
def kjPZ : NSZK.ParZ := ⟨1, 0, {n}, kjTZ, true, true, true⟩

set_option maxRecDepth 200000 in
theorem kj_lenZ : (lower2T Γkj eTyKj []).2.length = kjPZ.nt := by by_kernel

set_option maxRecDepth 200000 in
theorem kj_bodyZ : (lower2T Γkj eTyKj []).2[kjPZ.idx]? = some (true, kjWBody) := by by_kernel

set_option maxRecDepth 200000 in
/-- The checker accepts all {len(T)} claims. -/
theorem kj_labelsZ : NSZK.labelsZ kjPZ kjWBody kjPZ.T 0 = true := by by_kernel

set_option maxRecDepth 200000 in
/-- The main code goes to label 0 at a price of {price}, with the constant 0 as x, its words {lb} and {lj} as name's cap, no dst
    words (positions {ldb} and {ldl}, past its {n0}). -/
theorem kj_startZ : NSZK.startZ kjPZ (lower2T Γkj eTyKj []).1 {n0} {lb} {lj} {ldb} {ldl} = some ({price}, 0, 0) := by by_kernel

/-- Every run of the word program from a memory with name's zero Z - 1 cells in costs at most {price + a0} + {rz} * Z. -/
theorem kj_cheapZ (ρ₀ : List W) (hn : ρ₀.length = {n0}) (m : WMem) (Z : Nat) (hZ64 : Z ≤ 2 ^ 64)
    (hZ : NSZK.ZP m ⟨0, 0, ρ₀[{lj}]?.getD 0, ρ₀[{lb}]?.getD 0, ρ₀[{ldb}]?.getD 0, ρ₀[{ldl}]?.getD 0, Z⟩) :
    NS.Cheap (lower2T Γkj eTyKj []).2 ({price + a0} + {rz} * Z) (.run (lower2T Γkj eTyKj []).1 ρ₀ [], m) := by
  have h := NSZK.cheap_mainZ kj_lenZ kj_bodyZ kj_labelsZ kj_startZ (e := {ent(e0)}) rfl hn Z m
    ⟨Nat.zero_le _, Nat.le_of_lt (0 : W).isLt, Nat.zero_le _, hZ64⟩ (fun _ => hZ)
  intro k W₁ hr
  obtain ⟨t, h1, h2⟩ := h k W₁ hr
  exact ⟨t, by simp only at h1; omega, h2⟩

/-- The start's ZP, from `cares_count_x86j_steps`'s premises: Z = z + 1, index 0, name's cap (scaleLay name, Ln), no dst (its
    length 0, so ZP's dst clause holds of no cell). -/
theorem kj_startZP (name z : Int) (Ln : Nat) (fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0)
    (σ σf : Store) (hP : RegionAt name Ln fn σ)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hnR : (σ ⊎ σf).R.lookup name = some Ln) (x : W) :
    NSZK.ZP (scaleMem (σ ⊎ σf)) ⟨x, 0, BitVec.ofNat 64 Ln, scaleLay name, 0, 0, z.toNat + 1⟩ := by
  have hLnB : Ln ≤ 2 ^ 60 := by have := hpl name Ln hnR; omega
  have h0 : (0 : W).toInt = 0 := by decide
  have hzc : (NSZK.LP.mk x 0 (BitVec.ofNat 64 Ln) (scaleLay name) 0 0 (z.toNat + 1)).zi = z := by
    show (0 : W).toInt + (((z.toNat + 1 : Nat) : Int) - 1) = z
    rw [h0]; omega
  have hLs : (BitVec.ofNat 64 Ln).toInt = Ln := by
    rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨Nat.le_add_left 1 z.toNat, ?_, ?_, ?_, ?_⟩
  · rw [hzc]; exact hz0
  · rw [hzc, hLs]; exact hzL
  · rw [hzc]
    show BitVec.ofInt 8 (scaleMem (σ ⊎ σf) (cellAddr (scaleLay name) (BitVec.ofInt 64 z))).toInt = 0
    rw [S2BZ.kj_zero_word hP hw hpl hcl hnR hz0 hzL, S2BZ.ofInt8_ofInt64]; exact hzero
  · intro j _ hj1
    exact absurd hj1 (by show ¬ j.toInt < (0 : W).toInt; omega)

"""
    tt = top_theorem(old, Amach, rz, oA, orz)
    f1b = f"""
/-- NZ6: the bound in z is never above row 1020's bound in Ln (`cares_count_x86j_steps`, the same premises), and is {slack} below it
    at z = Ln - 1 (`cares_steps_z_tight`). -/
theorem cares_steps_z_le (z : Int) (Ln : Nat) (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) :
    {Amach} + {rz} * z.toNat + {slack} ≤ {oA} + {orz} * Ln := by omega

theorem cares_steps_z_tight (Ln : Nat) (h : 1 ≤ Ln) : {Amach} + {rz} * ((Ln : Int) - 1).toNat + {slack} = {oA} + {orz} * Ln := by
  omega

end Brownfield.S2BX

"""
    f1b += ''.join(f'#print axioms Brownfield.S2BX.{x}\n' for x in
                  ('kj_labelsZ', 'kj_startZ', 'kj_cheapZ', 'kj_startZP', 'cares_count_x86j_steps_z', 'cares_steps_z_le',
                   'cares_steps_z_tight'))
    f2 = f"""/-
  GENERATED by probes/steps2/mk_kj_steps_z.py from probes/steps2/cares_zk_claims.out (STATUS-vir row 1024,
  PREDICTIONS-STEPS-CARES-Z, NZ5). Do not edit; regenerate. The controls, named before they were run, each evaluated label by
  label so that a red names its labels: {'; '.join(f'{c} {ctl[c][0]}' for c in CIDS)}.
-/
import Brownfield.S2B.X86KjStepsZ

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS

"""
    for cid in CIDS:
        what, fails = ctl[cid]
        T2, P2 = control(cid, what, T, n)
        f2 += table(f'kjTZ_{cid.lower()}', T2, f'{cid}: {what}.') + '\n'
        f2 += (f"set_option maxRecDepth 200000 in\n/-- {cid}, {what} (predicted, cares_zk_claims.out: {fails}). -/\n"
               f"theorem kj_{cid.lower()} : NSZK.refusedZ {P2} kjWBody kjTZ_{cid.lower()} 0 = {fails} := by by_kernel\n\n")
    f2 += 'end Brownfield.S2BX\n'
    # the opens are the mode's own file's; the template's are c-ares's, the same lines as X86KjSteps.lean's
    tmpl_opens = 'open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB\nopen Brownfield.SL (NoZ)\nopen Brownfield.CK (cntK)\n'
    assert f1.count(tmpl_opens) == 1
    assert MODE != 'cares' or opens == tmpl_opens, opens
    f1 = f1.replace(tmpl_opens, opens)
    SEP = '\x00'
    f1, f1b, f2 = sub(f1 + SEP + f1b + SEP + f2).split(SEP)
    f1 = f1 + tt + f1b
    for text in (f1, f2):
        left = set(re.findall(r'\bkj\w*', text)) - {'kj_zero_word'}
        assert MODE == 'cares' or not left, (MODE, left)
    for path, text in ((OUT1, f1), (OUT2, f2)):
        with open(path, 'x', encoding='utf-8') as f:
            f.write(text)
        print('wrote', path, len(text.splitlines()), 'lines')


def top_theorem(old, Amach, rz, oA, orz):
    """the mode's row 1020-1022 theorem (c-ares's `cares_count_x86j_steps`), spliced: its premises verbatim, the bound in z, the
    cost from the mode's _cheapZ at Z = z + 1"""
    S, P = M['steps'], M['p']
    i = old.index(f'/-- **{S}.**')
    j = old.index('\nend Brownfield.S2BX', i)
    t = old[i:j]
    reps = [
        (t[:t.index(f'theorem {S} (')],
         f"/-- **{S}_z.** On the premises of `{S}`, {M['what']} reaches, after\n"
         f"    at most {Amach} + {rz} * z steps of the x86 model, z the index of name's first zero byte, a state that holds the value it\n"
         f"    returns. It says nothing of the machine's memory besides. -/\n"),
        (f'theorem {S} (', f'theorem {S}_z ('),
        (f'mm ≤ {oA} + {orz} * Ln ∧', f'mm ≤ {Amach} + {rz} * z.toNat ∧'),
        (f'  obtain ⟨t, ht, hcost⟩ := {P}_cheap [scaleLay name, BitVec.ofNat 64 Ln] rfl _ _ _ hrun\n',
         f'  obtain ⟨t, ht, hcost⟩ := {P}_cheapZ [scaleLay name, BitVec.ofNat 64 Ln] rfl _\n'
         f'    (z.toNat + 1) (by omega) ({P}_startZP name z Ln fn hz0 hzL hzero σ σf hP hw hpl hcl hnR _) _ _ hrun\n'),
        (t[t.index('  have hdL : '):t.index('  rcases NS.s3_refines_n')], ''),
        (f'    have := Nat.mul_le_mul_left {orz} hdL\n', ''),
    ]
    for a, b in reps:
        assert t.count(a) == 1, (t.count(a), a[:80])
        t = t.replace(a, b)
    return t


if __name__ == '__main__':
    main()
