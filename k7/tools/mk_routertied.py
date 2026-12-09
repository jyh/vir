#!/usr/bin/env python3
"""mk_routertied.py — generate k7/K7/RouterTied.lean (E-C4 (2), k7/EC4-TIED-PREDICTIONS.md T2-T3) with no retyped term.

  - Each theorem's PREMISES and PROOF are extracted from its untied original (K7/RouterX86.lean: router_x86;
    K7/RouterTriple86.lean: router_triple_x86_p, router_triple_x86), with only the theorem's own name and the one name its proof
    applies changed (S3.compile_x86 -> K7.compile_x86_tied; router_x86 -> router_x86_tied; router_triple_x86_p ->
    router_triple_x86_tied_p).
  - Each CONCLUSION is K7.compile_x86_tied's (K7/TiedK.lean) instantiated at the router by a counted token replacement: the
    lowering at [tcap]/F, the argument (.cap p), the loader's words and memory, scaleLay, tcap, and the S3./X86. qualifiers the
    router files use. Clause (3)'s source-step binder n is renamed t, because the router's statements bind n (the region size).
  - router_triple_x86_tied_p's conclusion is R4's post (as router_triple_x86_p's) AND clause (1)'s body at n = 87;
    router_triple_x86_tied's is the same at p = 0.
Every replacement must hit its expected count; leftovers of the generic names are refused. The output is opened 'x'.
Usage: python3 k7/tools/mk_routertied.py [--check]   (--check prints the file to stdout and writes nothing)
"""
import re
import subprocess
import sys

OUT = "k7/K7/RouterTied.lean"


def die(msg):
    sys.exit(f"mk_routertied: REFUSED: {msg}")


def root():
    return subprocess.run(["git", "rev-parse", "--show-toplevel"], check=True, capture_output=True).stdout.decode().strip()


def lines_of(path):
    with open(path, encoding="utf-8") as f:
        return f.read().splitlines(keepends=True)


def find1(ls, pred, what):
    hits = [i for i, l in enumerate(ls) if pred(l)]
    if len(hits) != 1:
        die(f"{what}: {len(hits)} matching lines, expected 1")
    return hits[0]


def decl(ls, name):
    """(premises, conclusion, proof) of `theorem name`: premises = the theorem line through the line ending ' :',
    conclusion = the lines after it through the line ending ':= by' (that suffix removed), proof = the indented lines after."""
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


def main():
    check = "--check" in sys.argv[1:]
    r = root()
    tied = lines_of(f"{r}/k7/K7/TiedK.lean")
    rx = lines_of(f"{r}/k7/K7/RouterX86.lean")
    rt = lines_of(f"{r}/k7/K7/RouterTriple86.lean")

    _, concl, _ = decl(tied, "compile_x86_tied")
    c = "".join(concl)
    nWN = c.count("WN (lower2T Γ₀ e []).2 ")
    reps = [
        ("(lower2T Γ₀ e [])", "(lower2T [tcap] F [])", 2 * nWN + 1),
        ("instL 0 vs e", "instL 0 [(Atom.const (.cap p) : Atom₂)] F", 3),
        ("ρw₀ [], m)", "(capWords scaleLay p n) [], scaleMem σ)", nWN),
        ("R3 C p L", "S3.R3 C P L", 4),
        ("runP p mm s", "X86.runP P mm s", 7),
        ("ResWhy L", "S3.ResWhy L", 3),
        ("ResExit L", "S3.ResExit L", 3),
        ("lay σ' τ (valOf w)", "scaleLay σ' tcap (valOf w)", 1),
        ("Layout σ' lay ∧ MemRel lay σ' m'", "Layout σ' scaleLay ∧ MemRel scaleLay σ' m'", 1),
        ("∀ n S, SrcN n ", "∀ t S, SrcN t ", 1),
        ("(n ≤ k ∨ ", "(t ≤ k ∨ ", 1),
    ]
    for old, new, n in reps:
        c = sub(c, old, new, n, "compile_x86_tied's conclusion")
    for left in ["Γ₀", "ρw₀", " vs ", " e ", "τ", " lay ", " lay)", "R3 C p", "runP p "]:
        if left in c:
            die(f"a generic name is left in the instantiated conclusion: '{left}'")
    if re.search(r"[^A-Za-z0-9_.']m\)", c):
        die("a bare `m)` (the generic word memory) is left in the conclusion")
    concl_x86 = c

    # Clause (1)'s body: the lines after its `∃ mm,` header up to the line before `(∀ S, Steps₂`, its last `) ∧` dropped.
    cl = concl_x86.splitlines(keepends=True)
    if not cl[0].lstrip().startswith("(∀ a σ' w, Steps₂") or not cl[0].rstrip().endswith("∃ mm,"):
        die("clause (1)'s first line is not where expected")
    s2 = find1(cl, lambda l: l.lstrip().startswith("(∀ S, Steps₂"), "clause (2)'s first line")
    body = cl[1:s2]
    if not body[-1].rstrip("\n").endswith(") ∧"):
        die("clause (1)'s last line does not end `) ∧`")
    body[-1] = body[-1].rstrip("\n")[: -len(") ∧")] + "\n"
    body = "".join(body)
    nWN1 = body.count("WN (lower2T [tcap] F []).2 ")
    if nWN1 != 3:
        die(f"clause (1) has {nWN1} word runs, expected 3 (DONE, OVF, RES)")
    body87 = sub(body, "(capWords scaleLay p n)", "(capWords scaleLay p 87)", nWN1, "clause (1) at n = 87")
    body0 = sub(body87, "(capWords scaleLay p 87)", "(capWords scaleLay 0 87)", nWN1, "clause (1) at p = 0")
    body0 = sub(body0, "(.cap p)", "(.cap 0)", body0.count("(.cap p)"), "clause (1) at p = 0")
    if " p " in body0 or " p)" in body0:
        die("p is left in clause (1) at p = 0")

    # router_x86_tied
    prem, _, prf = decl(rx, "router_x86")
    prem = "".join(prem)
    prem = sub(prem, "theorem router_x86 ", "theorem router_x86_tied ", 1, "router_x86's premises")
    prf = sub("".join(prf), "exact S3.compile_x86 ", "exact K7.compile_x86_tied ", 1, "router_x86's proof")
    x86 = prem + concl_x86.rstrip("\n") + " := by\n" + prf

    # router_triple_x86_tied_p
    prem, concl, prf = decl(rt, "router_triple_x86_p")
    prem = sub("".join(prem), "theorem router_triple_x86_p ", "theorem router_triple_x86_tied_p ", 1, "_p's premises")
    head = concl[0]
    if head.strip() != "RegionAt p 87 (postF f p) σ' ∧ ∃ mm,":
        die(f"router_triple_x86_p's conclusion head is not R4's post: {head!r}")
    prf = sub("".join(prf), "(router_x86 hR ", "(router_x86_tied hR ", 1, "_p's proof")
    tp = prem + head + body87.rstrip("\n") + " := by\n" + prf

    # router_triple_x86_tied
    prem, concl, prf = decl(rt, "router_triple_x86")
    prem = sub("".join(prem), "theorem router_triple_x86 ", "theorem router_triple_x86_tied ", 1, "the p = 0 premises")
    head = concl[0]
    if head.strip() != "RegionAt 0 87 (postF f 0) σ' ∧ ∃ mm,":
        die(f"router_triple_x86's conclusion head is not R4's post at 0: {head!r}")
    prf = sub("".join(prf), "exact router_triple_x86_p (p := 0) ", "exact router_triple_x86_tied_p (p := 0) ", 1, "the p = 0 proof")
    t0 = prem + head + body0.rstrip("\n") + " := by\n" + prf

    text = (
        "import K7.TiedK\n"
        "import K7.RouterX86\n"
        "import VIRL3.RouterTriple\n"
        "import VIRL2.Triples\n"
        "\n"
        "/-\n"
        "  O95, E-C4 (2) at K7 (k7/EC4-TIED-PREDICTIONS.md): `router_x86`, `router_triple_x86_p` and `router_triple_x86` restated\n"
        "  TIED, beside the originals (nothing proved is edited). Each is its original's premises and proof with the one theorem its\n"
        "  proof applies replaced by its tied twin; each conclusion is `K7.compile_x86_tied`'s (K7/TiedK.lean, E-C1's statement)\n"
        "  instantiated at the router. Generated by k7/tools/mk_routertied.py. Inside K7-a's rule: the instantiation, L3's R4, generic\n"
        "  L2 facts. Not imported by K7.lean (outside the default target).\n"
        "-/\n"
        "\n"
        "namespace K7\n"
        "open VIRL1 VIRL2 VIRC VIRL3 K5\n"
        "\n"
        "/-- **router_x86_tied.** `router_x86`'s premises; `K7.compile_x86_tied`'s three clauses at F: each clause's word state is\n"
        "REACHED by the word run (k word steps, k + 3 ≤ mm machine steps), and clause (1)'s final word memory is related to the final\n"
        "source store σ′ through the loader's layout. -/\n"
        + x86 +
        "\n"
        "/-- **router_triple_x86_tied_p.** `router_triple_x86_p`'s premises. For every finishing source run: the final store is R4's\n"
        "post-state, AND the machine is R3-related to a DONE word state REACHED by the word run whose memory is related to that final\n"
        "store (so R4's post-state reaches the machine's memory through the layout), or to a reached OVF word state, or in RES at a\n"
        "reached word state with `ResWhy`. -/\n"
        + tp +
        "\n"
        "/-- **router_triple_x86_tied.** `router_triple_x86_tied_p` at p = 0, as Addendum 8 did for the untied form. -/\n"
        + t0 +
        "\n"
        "end K7\n"
        "\n"
        "#print axioms K7.router_x86_tied\n"
        "#print axioms K7.router_triple_x86_tied_p\n"
        "#print axioms K7.router_triple_x86_tied\n"
    )
    print(f"mk_routertied: WN occurrences per conclusion {nWN}; {len(reps)} conclusion replacements at their counts; "
          f"{text.count(chr(10))} lines", file=sys.stderr)
    if check:
        sys.stdout.write(text)
        return
    with open(f"{r}/{OUT}", "x", encoding="utf-8") as f:
        f.write(text)
    print(f"mk_routertied: WROTE {OUT}", file=sys.stderr)


if __name__ == "__main__":
    main()
