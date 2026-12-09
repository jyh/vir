#!/usr/bin/env python3
"""mk_tiedproved.py — generate s3/S3/TiedProved.lean and s3/S3/TiedNoArith.lean (E-C4 (2), s3/EC4-TIED6-PREDICTIONS.md) with no
retyped term.

  A1 compile_x86_proved_tied   premises: compile_x86_proved's (Proved.lean), its name changed.
                               conclusion: compile_x86_tied's (Tied3.lean) clauses (1) and (3). CONTROL: the same cut of
                               compile_x86's conclusion (Cross3.lean) equals compile_x86_proved's, whitespace flattened.
                               proof: compile_x86_proved's `have` lines (h0; lift by lift3u + word_no_fault), then
                               compile_x86_tied's compile_refines line (c2 dropped), its refine (the clause (2) binder dropped)
                               and its clause (1) and (3) bullets, verbatim.
  A2 compile_x86_provedS_tied  the same over compile_x86_provedS (Contain.lean; hsub, lift3uS). CONTROL: provedS's conclusion
                               equals proved's.
  A4 compile_entry_run_tied    premises and proof: compile_entry_run's (Entry.lean), its name and the one theorem it applies
                               (compile_x86_provedS -> compile_x86_provedS_tied) changed. Its conclusion: the original's head
                               through `(∃ n₁,`, then A2's tied conclusion through the TOKEN MAP below, then the original's tail.
                               CONTROL: the map applied to compile_x86_provedS's ORIGINAL conclusion reproduces the original
                               compile_entry_run's inner clauses (head + map(provedS) + tail == compile_entry_run, flattened).
  A3 compile_x86_noarith_tied  premises: compile_x86_noarith's (NoArith.lean). conclusion: its clause (0), verbatim, then
                               compile_x86_noovf's conclusion (Tied3.lean), verbatim. proof: noarith's `have r` line,
                               `have hno := lower_noovf …` (in place of noovf's compile_noovf line), noovf's compile_x86_tied
                               line, noarith's refine (clause (0) discharged by gen_ovf), noovf's three bullets.
Every replacement and cut must hit its expected count; any count off is REFUSED. Outputs are opened 'x' (never overwritten).
Usage: python3 s3/tools/mk_tiedproved.py [--check]   (--check runs every control and writes nothing)
"""
import re
import subprocess
import sys

OUT_P = "s3/S3/TiedProved.lean"
OUT_N = "s3/S3/TiedNoArith.lean"


def die(msg):
    sys.exit(f"mk_tiedproved: REFUSED: {msg}")


def root():
    return subprocess.run(["git", "rev-parse", "--show-toplevel"], check=True, capture_output=True).stdout.decode().strip()


def lines_of(r, path):
    with open(f"{r}/{path}", encoding="utf-8") as f:
        return f.read().splitlines(keepends=True)


def find1(ls, pred, what):
    hits = [i for i, l in enumerate(ls) if pred(l)]
    if len(hits) != 1:
        die(f"{what}: {len(hits)} matching lines, expected 1")
    return hits[0]


def decl(ls, name):
    """(premises, conclusion, proof) of `theorem name`: premises = the theorem line through the first line ending ' :',
    conclusion = the lines after it through the first line ending ':= by' (that suffix removed), proof = the indented lines."""
    t = find1(ls, lambda l: l.startswith(f"theorem {name} "), f"theorem {name}")
    c = t
    while not ls[c].rstrip("\n").endswith(" :"):
        c += 1
    b = c + 1
    while not ls[b].rstrip("\n").endswith(":= by"):
        b += 1
    concl = ls[c + 1:b + 1]
    concl[-1] = concl[-1].rstrip("\n")[: -len(" := by")] + "\n"
    e = b + 1
    while e < len(ls) and ls[e].startswith("  "):
        e += 1
    return ls[t:c + 1], concl, ls[b + 1:e]


def sub(text, old, new, n, what):
    k = text.count(old)
    if k != n:
        die(f"{what}: '{old}' occurs {k} times, expected {n}")
    return text.replace(old, new)


def flat(s):
    return " ".join(s.split())


def drop_clause2(concl, what):
    i2 = find1(concl, lambda l: l.lstrip().startswith("(∀ S, Steps₂"), f"{what}: clause (2)'s first line")
    i3 = find1(concl, lambda l: l.lstrip().startswith("(∀ n S, SrcN"), f"{what}: clause (3)'s first line")
    if not i2 < i3:
        die(f"{what}: clause (2) does not precede clause (3)")
    return concl[:i2] + concl[i3:]


# A4's token map: compile_x86_provedS's generic names -> compile_entry_run's arguments (e, τ, σ, m, lay are the same names).
ENTRY_L = "(L.reRet (H₂ + 5) (basee + BitVec.ofNat 64 (bytes Ce (stubHead Ce))))"
ENTRY_MAP = {
    "Γ₀": "[tcap]",
    "vs": "[(Atom.const (.cap p₀) : Atom₂)]",
    "ρw₀": "[lay p₀, BitVec.ofNat 64 n₀]",
    "C": "Ce",
    "p": "P",
    "L": ENTRY_L,
    "s": "(runP P n₁ s)",
}
# A Lean identifier character (letters of any script, digits, _, ', subscripts, !, ?): a token is a maximal run of these not
# preceded by `.` (a field or a dotted constructor is never a variable).
IDCH = r"[\w'₀-₉!?]"
TOKEN = re.compile(r"(?<![\w'₀-₉!?.])(" + "|".join(sorted((re.escape(k) for k in ENTRY_MAP), key=len, reverse=True)) + r")(?!" + IDCH + ")")


def tmap(text):
    hits = {}

    def rep(mo):
        hits[mo.group(1)] = hits.get(mo.group(1), 0) + 1
        return ENTRY_MAP[mo.group(1)]

    return TOKEN.sub(rep, text), hits


def main():
    check = "--check" in sys.argv[1:]
    r = root()
    tied3 = lines_of(r, "s3/S3/Tied3.lean")
    cross3 = lines_of(r, "s3/S3/Cross3.lean")
    proved = lines_of(r, "s3/S3/Proved.lean")
    contain = lines_of(r, "s3/S3/Contain.lean")
    entry = lines_of(r, "s3/S3/Entry.lean")
    noar = lines_of(r, "s3/S3/NoArith.lean")

    _, c_x86, _ = decl(cross3, "compile_x86")
    _, c_tied, p_tied = decl(tied3, "compile_x86_tied")
    pre_pr, c_pr, p_pr = decl(proved, "compile_x86_proved")
    pre_prS, c_prS, p_prS = decl(contain, "compile_x86_provedS")
    pre_en, c_en, p_en = decl(entry, "compile_entry_run")
    pre_na, c_na, p_na = decl(noar, "compile_x86_noarith")
    _, c_noovf, p_noovf = decl(tied3, "compile_x86_noovf")

    # ---- A1 / A2 controls and conclusion
    if flat("".join(drop_clause2(c_x86, "compile_x86"))) != flat("".join(c_pr)):
        die("CONTROL A1: compile_x86's clauses (1) and (3) are not compile_x86_proved's conclusion")
    if flat("".join(c_prS)) != flat("".join(c_pr)):
        die("CONTROL A2: compile_x86_provedS's conclusion is not compile_x86_proved's")
    c_a1 = "".join(drop_clause2(c_tied, "compile_x86_tied"))

    # ---- the tied proof's pieces (compile_x86_tied's)
    pt = "".join(p_tied)
    cr = [l for l in p_tied if l.startswith("  obtain ⟨-, c2, c3⟩ := compile_refines ")]
    if len(cr) != 1:
        die(f"compile_x86_tied's compile_refines line: {len(cr)}")
    cr13 = sub(cr[0], "obtain ⟨-, c2, c3⟩", "obtain ⟨-, -, c3⟩", 1, "the compile_refines line")
    ref = "  refine ⟨fun a σ' w hs hw' => ?_, fun S hs hF => ?_, fun n S hn => ?_⟩\n"
    if pt.count(ref) != 1:
        die("compile_x86_tied's refine line")
    ref13 = "  refine ⟨fun a σ' w hs hw' => ?_, fun n S hn => ?_⟩\n"
    bul = [i for i, l in enumerate(p_tied) if l.startswith("  · ")]
    if len(bul) != 3:
        die(f"compile_x86_tied's proof has {len(bul)} bullets, expected 3")
    b1 = "".join(p_tied[bul[0]:bul[1]])
    b3 = "".join(p_tied[bul[2]:])
    if not b1.startswith("  · rcases compile_refines_mem ") or not b3.startswith("  · obtain ⟨k, W', hW, hP⟩ := c3 n S hn\n"):
        die("compile_x86_tied's clause (1) or (3) bullet is not where expected")

    def tied_proof(p_orig, what, lift_name):
        """The original's lines before its compile_refines line (h0, lift), then the tied pieces."""
        i = find1(p_orig, lambda l: l.startswith("  obtain ⟨c1, -, c3⟩ := compile_refines "), f"{what}'s compile_refines line")
        head = "".join(p_orig[:i])
        if head.count(f"    {lift_name} (I₀ := ") != 1 or not head.startswith("  have h0 := s2_init "):
            die(f"{what}'s h0/lift lines are not where expected")
        return head + cr13 + ref13 + b1 + b3

    pf_a1 = tied_proof(p_pr, "compile_x86_proved", "lift3u")
    pf_a2 = tied_proof(p_prS, "compile_x86_provedS", "lift3uS")
    a1 = sub("".join(pre_pr), "theorem compile_x86_proved ", "theorem compile_x86_proved_tied ", 1, "A1's premises") + \
        c_a1.rstrip("\n") + " := by\n" + pf_a1
    a2 = sub("".join(pre_prS), "theorem compile_x86_provedS ", "theorem compile_x86_provedS_tied ", 1, "A2's premises") + \
        c_a1.rstrip("\n") + " := by\n" + pf_a2

    # ---- A4: compile_entry_run's head through `(∃ n₁,`, A2's tied conclusion mapped, the tail
    k = find1(c_en, lambda l: l.strip() == "(∃ n₁,", "compile_entry_run's `(∃ n₁,` line")
    en_head = "".join(c_en[:k + 1])
    en_rest = flat("".join(c_en[k + 1:]))
    m_orig, hits_o = tmap("".join(c_prS))
    m_orig = flat(m_orig)
    if not en_rest.startswith(m_orig):
        die("CONTROL A4: the token map applied to compile_x86_provedS's conclusion does not reproduce compile_entry_run's")
    tail = en_rest[len(m_orig):]
    if tail != "))":
        die(f"CONTROL A4: after the mapped clauses compile_entry_run's conclusion has {tail!r}, expected '))'")
    m_tied, hits_t = tmap(c_a1)
    for key in ENTRY_MAP:
        if hits_o.get(key, 0) == 0 or hits_t.get(key, 0) == 0:
            die(f"the token '{key}' maps nothing (original {hits_o.get(key, 0)}, tied {hits_t.get(key, 0)})")
    m_tied_lines = ["    " + l if l.strip() else l for l in m_tied.splitlines(keepends=True)]
    m_tied_txt = "".join(m_tied_lines).rstrip("\n") + tail + "\n"
    c_a4 = en_head + m_tied_txt
    i_set = find1(entry, lambda l: l.startswith("theorem compile_entry_run "), "compile_entry_run")
    if entry[i_set - 1].startswith("/--"):
        pass
    pre4 = sub("".join(pre_en), "theorem compile_entry_run ", "theorem compile_entry_run_tied ", 1, "A4's premises")
    pf4 = sub("".join(p_en), "    exact compile_x86_provedS [tcap] ", "    exact compile_x86_provedS_tied [tcap] ", 1, "A4's proof")
    a4 = pre4 + c_a4.rstrip("\n") + " := by\n" + pf4

    # ---- A3: noarith's clause (0), then compile_x86_noovf's conclusion
    j = find1(c_na, lambda l: l.lstrip().startswith("(∀ a σ' w, Steps₂"), "noarith's clause (1)")
    c0 = "".join(c_na[:j])
    if not c0.lstrip().startswith("(∀ x pc, gen (C.withOvf x) pc") or not c0.rstrip("\n").endswith(") ∧"):
        die("noarith's clause (0) is not where expected")
    c_a3 = c0 + "".join(c_noovf)
    pn = "".join(p_noovf)
    hno_line = [l for l in p_noovf if l.startswith("  have hno := compile_noovf ")]
    tied_call = find1(p_noovf, lambda l: l.startswith("  obtain ⟨c1, c2, c3⟩ := compile_x86_tied "), "noovf's compile_x86_tied line")
    nref = [i for i, l in enumerate(p_noovf) if l.startswith("  refine ")]
    if len(hno_line) != 1 or len(nref) != 1 or not (tied_call < nref[0]):
        die("compile_x86_noovf's proof lines are not where expected")
    tied_lines = "".join(p_noovf[tied_call:nref[0]])
    noovf_bul = "".join(p_noovf[nref[0] + 1:])
    if sum(1 for l in p_noovf[nref[0] + 1:] if l.startswith("  · ")) != 3 or noovf_bul.count("(hno k W' hW)") != 3:
        die("compile_x86_noovf's bullets are not three, each refuting OVF by hno")
    r_line = find1(p_na, lambda l: l.startswith("  have r := lower2T_noOvf "), "noarith's `have r` line")
    h_line = find1(p_na, lambda l: l.startswith("  have hno := lower_noovf "), "noarith's `have hno` line")
    na_ref = find1(p_na, lambda l: l.startswith("  refine ⟨fun x pc => ⟨gen_ovf "), "noarith's refine")
    na_ref_txt = p_na[na_ref] + p_na[na_ref + 1]
    if not p_na[na_ref + 1].rstrip().endswith("fun n S hn => ?_⟩"):
        die("noarith's refine is not two lines")
    pf3 = p_na[r_line] + p_na[h_line] + tied_lines + na_ref_txt + noovf_bul
    a3 = sub("".join(pre_na), "theorem compile_x86_noarith ", "theorem compile_x86_noarith_tied ", 1, "A3's premises") + \
        c_a3.rstrip("\n") + " := by\n" + pf3

    text_p = (
        "/-\n"
        "  O95 compiler, E-C4 (2) (s3/EC4-TIED6-PREDICTIONS.md): `compile_x86_proved`, `compile_x86_provedS` and\n"
        "  `compile_entry_run` restated with their word states TIED, beside the originals, by E-C1's route (errata/ERRATA-COMPILER.md).\n"
        "  Generated by s3/tools/mk_tiedproved.py: each theorem's premises are its original's text; each conclusion is\n"
        "  `compile_x86_tied`'s (Tied3.lean), cut and instantiated as the original's was cut from `compile_x86`'s; each proof is the\n"
        "  original's lowering lines and Tied3's clause proofs. Every import exists byte for byte at k7's s3 pin (859bce8), so k7 can\n"
        "  copy this file. Nothing proved is edited. Not imported by S3.lean (outside the default target).\n"
        "-/\n"
        "import S3.Proved\n"
        "import S3.Contain\n"
        "import S3.Entry\n"
        "import VIRC.Driver\n"
        "\n"
        "namespace S3\n"
        "open VIRC VIRL1 VIRL2 X86\n"
        "\n"
        "/-- **compile_x86_proved_tied.** `compile_x86_proved`'s premises; `compile_x86_tied`'s clauses (1) and (3): each clause's word\n"
        "state is REACHED by the word run (k word steps, k + 3 ≤ mm machine steps), and clause (1)'s final word memory is related to the\n"
        "final source store. No FAULT clause, as the original. -/\n"
        + a1 +
        "\n"
        "/-- **compile_x86_provedS_tied.** `compile_x86_proved_tied` for a program that CONTAINS `lower3u`'s code (`hsub`). -/\n"
        + a2 +
        "\n"
        "set_option maxHeartbeats 1000000 in\n"
        "/-- **compile_entry_run_tied.** `compile_entry_run` with e's run matched as `compile_x86_provedS_tied` states it (at the\n"
        "re-pointed layout): the DONE side reached by e's word run, with its memory related to the final store. -/\n"
        + a4 +
        "\n"
        "end S3\n"
        "\n"
        "#print axioms S3.compile_x86_proved_tied\n"
        "#print axioms S3.compile_x86_provedS_tied\n"
        "#print axioms S3.compile_entry_run_tied\n"
    )
    text_n = (
        "/-\n"
        "  O95 compiler, E-C4 (2) (s3/EC4-TIED6-PREDICTIONS.md): `compile_x86_noarith` (K-M2) restated with its word states TIED,\n"
        "  beside the original, by E-C1's route. Generated by s3/tools/mk_tiedproved.py: the original's premises and clause (0);\n"
        "  clauses (1)-(3) are `compile_x86_noovf`'s (Tied3.lean), proved as it proves them with `lower_noovf` (no word run reaches\n"
        "  OVF, by the lowering) in place of `compile_noovf`. Nothing proved is edited. Not imported by S3.lean.\n"
        "-/\n"
        "import S3.Tied3\n"
        "import S3.NoArith\n"
        "\n"
        "namespace S3\n"
        "open VIRC VIRL1 VIRL2 X86\n"
        "\n"
        "/-- **compile_x86_noarith_tied.** `compile_x86_noarith`'s premises and clause (0); `compile_x86_noovf`'s three clauses, with NO\n"
        "overflow disjunct and no `SrcInRange` premise: each word state REACHED by the word run, clause (1)'s memory related to the\n"
        "final store; or RES. -/\n"
        + a3 +
        "\n"
        "end S3\n"
        "\n"
        "#print axioms S3.compile_x86_noarith_tied\n"
    )
    print("mk_tiedproved: CONTROLS A1 (compile_x86 (1)+(3) = proved), A2 (provedS = proved), A4 (map(provedS) = entry_run's inner,"
          f" tail '))') HOLD; map hits original {dict(sorted(hits_o.items()))}, tied {dict(sorted(hits_t.items()))}; "
          f"{text_p.count(chr(10))} + {text_n.count(chr(10))} lines", file=sys.stderr)
    if check:
        return
    for path, text in ((OUT_P, text_p), (OUT_N, text_n)):
        with open(f"{r}/{path}", "x", encoding="utf-8") as f:
            f.write(text)
        print(f"mk_tiedproved: WROTE {path}", file=sys.stderr)


if __name__ == "__main__":
    main()
