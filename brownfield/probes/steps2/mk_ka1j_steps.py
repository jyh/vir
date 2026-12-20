#!/usr/bin/env python3
"""STATUS-vir row 1022 (PREDICTIONS-STEPS-CARES-A1, pinned at 035f14f7): mk_kj_steps.py (row 1020) for agent A1's text of the
count, made by a script of the seat kit: KA1j's names, files and theorem (`kA1j_roomy`). It writes
Brownfield/S2B/X86KA1jSteps.lean and X86KA1jStepsCtl.lean FROM probes/steps2/cares_a1_claims.out and the printer log, and the x86
theorem's premises FROM Brownfield/S2B/TotalKA1j.lean's `cares_count_a1_x86j_value_reaches`. Row 1020's paragraph follows, its
names Kj's: mk_uj_steps.py (row 1017) with:
  - this term's names (Γkj, eTyKj, kjTr; the term has NO parameters, so no `(size k : Int)` anywhere) and the words of its start
    (n0 2: MAIN's words w100, w101; lj 1; the x word px = 5, a constant 0 in MAIN);
  - the proof of the x86 theorem on mk_dn_steps.py's route (row 1010), the route `cares_count_x86j_value` itself takes (G,
    `compile_x86_noovf`): the word run from `kj_compile_noovf` (EnvKj.lean), its value by `kj_value_typed`, priced by `kj_cheap`,
    then `NS.s3_refines_n` with `word_no_fault`, and `kj_roomy` against the exit out of room;
  - the control statement for the premises comparison is unesc_x86j_reaches (TotalUj.lean), which must differ.
Nothing is typed here that the .out or the log holds: the claims, the main code's price, lj, n0 and each control's refused labels are
read from them. Refuses to overwrite either output.
usage (from brownfield/): python3 -I -B probes/steps2/mk_ka1j_steps.py probes/steps2/cares_a1_claims.out logs/bf-1288.log
"""
import re, sys

M64 = 2 ** 64
REACHES = ('Brownfield/S2B/TotalKA1j.lean', 'cares_count_a1_x86j_value_reaches')
CONTROL = ('Brownfield/S2B/TotalUj.lean', 'unesc_x86j_reaches')
OUT1, OUT2 = 'Brownfield/S2B/X86KA1jSteps.lean', 'Brownfield/S2B/X86KA1jStepsCtl.lean'
STEPS = 'cares_count_a1_x86j_steps'
LST = '[scaleLay name, BitVec.ofNat 64 Ln]'

def parse(path, log):
    out = open(path, encoding='utf-8').read()
    tbl = []
    for g in re.finditer(r'^CLAIM (\d+) (\d+) (\d+) (\d+) (true|false) (\d+) (\d+) (\d+) (\d+|M) (\d+|M) (\d+|M) (\d+|M)$', out, re.M):
        k, px, pi, pl, zi, a, rx, rd, xl, xh, dl, dh = g.groups()
        assert int(k) == len(tbl), (k, len(tbl))
        v = lambda s: M64 if s == 'M' else int(s)
        tbl.append(dict(px=int(px), pi=int(pi), pl=int(pl), zi=zi == 'true', a=int(a), rx=int(rx), rd=int(rd),
                        xl=v(xl), xh=v(xh), dl=v(dl), dh=v(dh)))
    s, k0, lj = (int(x) for x in re.search(r'^START (\d+) (\d+) (\d+)$', out, re.M).groups())
    assert re.search(r'^CHECKED paths=\d+ failing=0$', out, re.M), 'the model does not pass: nothing to write'
    ctl = {}
    for cid in ('C1', 'C2', 'C3'):
        line = re.search(rf'^{cid} (.*)$', out, re.M).group(1)
        tail = line.split("with the table's a:", 1)[1] if cid == 'C1' else line
        ctl[cid] = (line, sorted({int(x) for x in re.findall(r'FAIL label (\d+):', tail)}))
    lg = open(log, encoding='utf-8').read()
    m = re.search(r'^table length nt=(\d+); MAIN: price (\d+) f=(\d+) words\((\d+)\) (.*)$', lg, re.M)
    nt, price, idx, n = int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4))
    assert price == s and k0 == 0, (price, s, k0)
    main_words = dict(w.split(':', 1) for w in m.group(5).split())
    n0 = len({v for v in main_words.values() if re.fullmatch(r'w1\d\d', v)})
    px = tbl[0]['px']
    assert main_words.get(str(px)) == '0', ('the x word must be the constant 0 in MAIN', px, main_words.get(str(px)))
    return tbl, dict(nt=nt, idx=idx, n=n, price=price, lj=lj, n0=n0), ctl

def statement(path, name):
    s = open(path, encoding='utf-8').read()
    i = s.index(f'theorem {name} ')
    stmt = s[i:s.index(':=', i)]
    k = stmt.rindex(') :\n')
    return stmt[len(f'theorem {name} '):k + 1], stmt[k + len(') :\n'):].rstrip()

def norm(b):
    return ' '.join(b.split())

def num(v):
    return '2 ^ 64' if v == M64 else str(v)

def ent(e):
    return (f"⟨{e['px']}, {e['pi']}, {e['pl']}, {'true' if e['zi'] else 'false'}, {e['a']}, {e['rx']}, {e['rd']}, "
            f"⟨{num(e['xl'])}, {num(e['xh'])}, {num(e['dl'])}, {num(e['dh'])}⟩⟩")

def table(name, T, doc):
    rows = [ent(e) for e in T]
    body = ',\n    '.join(', '.join(rows[i:i + 2]) for i in range(0, len(rows), 2))
    return f"/-- {doc} -/\ndef {name} : List NSL.EntL :=\n  [{body}]\n"

def main():
    T, P, ctl = parse(sys.argv[1], sys.argv[2])
    e0 = T[0]
    assert e0['zi'] and e0['rx'] == 0 and (e0['xl'], e0['xh'], e0['dl'], e0['dh']) == (0, M64, 0, M64), 'label 0: zi, rx 0, the full box'
    assert P['n0'] == 2 and P['lj'] == 1, "the driver words of cares_count_a1_x86j_value_reaches are (name, Ln): lj must be 1 (Ln)"
    A, RD = P['price'] + e0['a'], e0['rd']
    binders, concl = statement(*REACHES)
    head = "∃ σ' mm, ("
    assert concl.count(head) == 1 and concl.lstrip().startswith(head), concl[:80]
    bound = f'{A + 3} + {RD} * Ln'
    concl2 = concl.replace(head, f"∃ σ' mm, mm ≤ {bound} ∧ (", 1)
    ent0 = ent(e0)
    dpos = sorted(k for k, e in enumerate(T) if e['dl'] > 0)
    hdr = f"""/-
  GENERATED by probes/steps2/mk_ka1j_steps.py from probes/steps2/cares_a1_claims.out (STATUS-vir row 1022, PREDICTIONS-STEPS-CARES-A1).
  Do not edit; regenerate. HOW SOON agent A1's text of c-ares 1.11.0's count, compiled (hardened), returns its value: within `{bound}` steps of the x86 model
  the machine holds the value the count returns, Ln name's capability length. The C function and its term write no memory; the
  bound, like the theorem, says nothing of the machine's memory besides (the read of rows 1018-1020, F7). The premises are those
  of `{REACHES[1]}` (copied as text); none is added.
  - `ka1jTL`: a claim for each of the dispatcher's {len(T)} labels (StepsCheckK.lean as it stands): one measure d = toNat (word
    {e0['pl']} - word {T[1]['pi']}), name's capability; label 0 `zi`; rd {RD}; d raised at entry to labels {', '.join(map(str, dpos))}.
  - `ka1j_labels`: the checker accepts them; the kernel evaluates it on the compiled code (the term has no parameters).
  - `ka1j_start`: the main code reaches label 0 at a price of {P['price']} with its word {P['lj']} (Ln) as the length.
-/
"""
    f1 = hdr + f"""import Brownfield.StepsCheckK
import Brownfield.S2B.TotalKA1j

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB
open Brownfield.SL (NoZ)
open Brownfield.CRA1 (cntA1)

{table('ka1jTL', T, 'The claims, label by label (cares_a1_claims.out): x, index and length words, zi, a, the two rates, the box.')}
/-- One function in the table, the dispatcher, with {P['n']} words of argument; X-TEST's offsets and D-LOAD/D-STORE on. -/
def ka1jPL : NSL.ParL := ⟨{P['nt']}, {P['idx']}, {P['n']}, ka1jTL, true, true⟩

/-- The dispatcher's code. -/
def ka1jWBody : WCode :=
  match (lower2T Γka1j eTyKA1j []).2 with
  | (_, b) :: _ => b
  | [] => .ret (.imm [])

set_option maxRecDepth 200000 in
theorem ka1j_lenK : (lower2T Γka1j eTyKA1j []).2.length = ka1jPL.nt := by by_kernel

set_option maxRecDepth 200000 in
theorem ka1j_bodyK : (lower2T Γka1j eTyKA1j []).2[ka1jPL.idx]? = some (true, ka1jWBody) := by by_kernel

set_option maxRecDepth 200000 in
/-- The checker accepts all {len(T)} claims. -/
theorem ka1j_labels : NSK.labelsK ka1jPL ka1jWBody ka1jPL.T 0 = true := by by_kernel

set_option maxRecDepth 200000 in
/-- The main code goes to label 0 at a price of {P['price']}, with the constant 0 as x and its word {P['lj']} as the length. -/
theorem ka1j_start :
    NSL.startL ka1jPL (lower2T Γka1j eTyKA1j []).1 {P['n0']} {P['lj']} = some ({P['price']}, 0, 0) := by by_kernel

/-- Every run of the word program costs at most {P['price']} + {e0['a']} + {RD} * d, d the length word's toInt (the main code's word {P['lj']}). -/
theorem ka1j_cheap (ρ₀ : List W) (hn : ρ₀.length = {P['n0']}) (m : WMem) :
    NS.Cheap (lower2T Γka1j eTyKA1j []).2
      ({P['price']} + ({e0['a']} + {e0['rx']} * (0 : W).toNat +
        {RD} * (NSL.LP.mk 0 0 (ρ₀[{P['lj']}]?.getD 0)).d))
      (.run (lower2T Γka1j eTyKA1j []).1 ρ₀ [], m) :=
  NSK.cheap_mainK ka1j_lenK ka1j_bodyK ka1j_labels ka1j_start (e := {ent0}) rfl hn
    ⟨Nat.zero_le _, Nat.le_of_lt (0 : W).isLt, Nat.zero_le _, NSL.LP.d_le _⟩ m

/-- Name's length's d is at most Ln. -/
theorem ka1j_d_le (x : W) (Ln : Nat) (h : Ln < 2 ^ 63) : (NSL.LP.mk x 0 (BitVec.ofNat 64 Ln)).d ≤ Ln := by
  rw [NSL.LP.d_zero, BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]
  simp

/-- **{STEPS}.** On the premises of `{REACHES[1]}`, agent A1's text of the count, compiled, reaches, after at most
    {bound} steps of the x86 model, a state that holds the value it returns. It says nothing of the machine's
    memory besides. -/
theorem {STEPS} """ + binders + " :\n" + concl2 + f""" := by
  obtain ⟨a, w, σ', hs, hwv⟩ := Brownfield.S2BS.ka1j_typed_halts name z Ln fn hz0 hzL hzero hnz hK hbyte σ σf hP hd hw
  obtain ⟨hL', hM⟩ := loader_ok hw hpl hcl
  have hLnB : Ln ≤ 2 ^ 60 := by have := hpl name Ln hnR; omega
  have hNF := ka1j_noFaultPV name z Ln fn hz0 hzL hzero hnz hK hbyte σ σf hP hd hw
  have h0 := VIRC.B.s2_init Γka1j [true] eTyKA1j ka1jTr
    (([.const (.cap name)] : List Atom₂).map valOf) _ ka1j_typedB ka1j_wfB ka1j_fnOk ka1j_ok2 (envRel_cap1 hnR) hL' hM
  obtain ⟨n, ws, m', hrun, hv⟩ := Brownfield.S2BE.ka1j_compile_noovf name Ln (σ ⊎ σf) hw hpl hcl hnR
    (ka1j_srcInRange_typed name Ln (σ ⊎ σf) hnR hLnB) a σ' w hs hwv
  rw [(ka1j_value_typed name z Ln fn hz0 hzL hzero hnz hK hbyte σ σf hP hd hw a w σ' hs hwv).1] at hv
  obtain ⟨t, ht, hcost⟩ := ka1j_cheap {LST} rfl _ _ _ hrun
  have hdL : (NSL.LP.mk 0 0 (({LST} : List W)[{P['lj']}]?.getD 0)).d ≤ Ln :=
    ka1j_d_le 0 Ln (by omega)
  rcases NS.s3_refines_n
    (I₀ := (.run (lowerT eTyKA1j) (([.const (.cap name)] : List Atom₂).map valOf) [], σ ⊎ σf))
    hCdef hp hC hbytes ka1j_hT hNm hNt hLy hcanon hretc hstub hD hrip h0 hlive
    (fun j W₁ hj => S3.B.word_no_fault Γka1j [true] eTyKA1j ka1jTr [.const (.cap name)] _
      ka1j_typedB ka1j_wfB ka1j_fnOk ka1j_ok2 (ka1j_hlen name) (ka1j_good name) ka1j_hT (envRel_cap1 hnR) hL' hM hNF hj) hcost
    with ⟨mm, hmm, hR3⟩ | ⟨j, Wr, hW, hr⟩
  · refine ⟨σ', mm, ?_, ws, m', hR3, hv⟩
    have := Nat.mul_le_mul_left {RD} hdL
    omega
  · exact absurd hr (RT.roomy_noRes kA1j_roomy rfl hEnv hStk j Wr hW)

end Brownfield.S2BX

#print axioms Brownfield.S2BX.ka1j_labels
#print axioms Brownfield.S2BX.ka1j_start
#print axioms Brownfield.S2BX.ka1j_cheap
#print axioms Brownfield.S2BX.{STEPS}
"""
    # the controls, each a change named in the pinned predictions, its refused labels read from the .out (the model's)
    rdk = [k for k, e in enumerate(T) if e['rd'] > 0]
    v1 = [dict(e, rd=e['rd'] - 1) if k in rdk else e for k, e in enumerate(T)]
    amax = max(range(len(T)), key=lambda k: T[k]['a'])
    v2 = [dict(e, a=e['a'] - 1) if k == amax else e for k, e in enumerate(T)]
    variants = [('KX1', v1, None, f"rd {RD - 1} at every label with rd > 0", ctl['C1'][1]),
                ('KX2', v2, None, f"label {amax}'s a less 1 ({T[amax]['a'] - 1})", ctl['C2'][1]),
                ('KX3', T, f"⟨{P['nt']}, {P['idx']}, {P['n']}, ka1jTL, true, false⟩", "dload off (D-LOAD and D-STORE)", ctl['C3'][1])]
    f2 = f"""/-
  GENERATED by probes/steps2/mk_ka1j_steps.py from probes/steps2/cares_a1_claims.out (STATUS-vir row 1022, PREDICTIONS-STEPS-CARES-A1).
  Do not edit; regenerate. The controls KX1 to KX3, named in the predictions before any instance line, each evaluated label by
  label (`refusedK`) so that a red names its labels; the lists are the model's (cares_a1_claims.out C1 to C3).
-/
import Brownfield.S2B.X86KA1jSteps

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS

"""
    for cid, TT, par, what, refused in variants:
        name = f"ka1jTL_{cid.lower()}"
        if TT is not T:
            f2 += table(name, TT, f"{cid}: {what}.") + '\n'
        tname = name if TT is not T else 'ka1jTL'
        par = par or f"⟨{P['nt']}, {P['idx']}, {P['n']}, {tname}, true, true⟩"
        f2 += (f"set_option maxRecDepth 200000 in\n/-- {cid}, {what} (predicted, cares_a1_claims.out: {refused}). -/\n"
               f"theorem ka1j_{cid.lower()} : NSK.refusedK {par} ka1jWBody {tname} 0 = "
               f"{refused} := by by_kernel\n\n")
    f2 += "end Brownfield.S2BX\n\n" + ''.join(f"#print axioms Brownfield.S2BX.ka1j_{cid.lower()}\n" for cid, *_ in variants)
    i = f1.index(f'theorem {STEPS} ')
    stmt = f1[i:f1.index(':=', i)]
    k = stmt.rindex(') :\n')
    got = norm(stmt[len(f'theorem {STEPS} '):k + 1])
    want = norm(statement(*REACHES)[0])
    other = norm(statement(*CONTROL)[0])
    print(f'premises: {STEPS} {len(got)} chars, {REACHES[1]} {len(want)} chars: {"EQUAL" if got == want else "DIFFER"}; '
          f'control {CONTROL[1]} {len(other)} chars: {"DIFFERS, as it must" if other != got else "EQUAL: the comparison is blind"}')
    assert got == want and other != got
    print(f'bound: {bound}; claims {len(T)}; controls ' + '; '.join(f'{c} {r}' for c, _, _, _, r in variants))
    for path, text in ((OUT1, f1), (OUT2, f2)):
        with open(path, 'x', encoding='utf-8') as fh:
            fh.write(text)
        print(f'wrote {path}: {text.count(chr(10))} lines')

if __name__ == '__main__':
    main()
