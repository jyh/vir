#!/usr/bin/env python3
"""mk_routertiedproved.py — generate k7/K7/RouterTiedProved.lean (E-C4 (2), s3/EC4-TIED6-PREDICTIONS.md P1, P3) with no retyped
term.

  B1 router_triple_x86_proved_tied_p  premises and proof: router_triple_x86_proved_p's (K7/RouterProved.lean), its name and the
        one theorem it applies (S3.compile_x86_proved -> K7.compile_x86_proved_tied) changed. Conclusion: R4's post (the
        original's head line, checked) AND clause (1)'s body of K7.compile_x86_proved_tied (K7/TiedProvedK.lean) through MAP_B1.
        CONTROL: MAP_B1 applied to S3.compile_x86_proved's ORIGINAL clause (1) body (s3/S3/Proved.lean, as k7 pins it) reproduces
        the original's machine conjunct, whitespace flattened.
  B2 router_entry_tied  premises and proof: router_entry's (K7/RouterEntry.lean), its name and the one theorem it applies
        (S3.compile_entry_run -> K7.compile_entry_run_tied) changed. Conclusion: K7.compile_entry_run_tied's whole conclusion
        through MAP_B2. CONTROL: MAP_B2 applied to S3.compile_entry_run's ORIGINAL conclusion (s3/S3/Entry.lean) reproduces
        router_entry's, whitespace flattened.
Every key of each map must hit in both the control's text and the tied text; any count off is REFUSED. Output opened 'x'.
Usage: python3 k7/tools/mk_routertiedproved.py [--check]   (--check runs the controls and writes nothing)
"""
import re
import subprocess
import sys

OUT = "k7/K7/RouterTiedProved.lean"
IDCH = r"[\w'₀-₉!?]"

# compile_x86_proved's generic names -> router_triple_x86_proved_p's instance (as router_x86 instantiates compile_x86 at F).
MAP_B1 = {
    "Γ₀": "[tcap]", "e": "F", "ρw₀": "(capWords scaleLay p 87)", "m": "scaleMem σ", "p": "P", "lay": "scaleLay", "τ": "tcap",
    "R3": "S3.R3", "runP": "X86.runP", "ResWhy": "S3.ResWhy", "ResExit": "S3.ResExit",
}
# compile_entry_run's names -> router_entry's arguments and the qualifiers K7's files use.
MAP_B2 = {
    "d": "dF", "e": "F", "τ": "tcap", "lay": "scaleLay", "n₀": "87",
    "R3": "S3.R3", "runP": "X86.runP", "ResWhy": "S3.ResWhy", "ResExit": "S3.ResExit", "AtFaultX": "S3.AtFaultX",
    "bytes": "S3.bytes", "stubHead": "S3.stubHead", "L.reRet": "S3.Lay3.reRet L",
}


def die(msg):
    sys.exit(f"mk_routertiedproved: REFUSED: {msg}")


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


def mapper(mp):
    tok = re.compile(r"(?<![\w'₀-₉!?.])(" + "|".join(sorted((re.escape(k) for k in mp), key=len, reverse=True)) + r")(?!" + IDCH + ")")

    def run(text):
        hits = {}

        def rep(mo):
            hits[mo.group(1)] = hits.get(mo.group(1), 0) + 1
            return mp[mo.group(1)]

        return tok.sub(rep, text), hits

    return run


def clause1_body(concl, what):
    """The lines of clause (1) after its `∀ a σ' w, … ∃ mm,` header, through the line before clause (3)'s, its `) ∧` dropped."""
    if not concl[0].lstrip().startswith("(∀ a σ' w, Steps₂") or not concl[0].rstrip().endswith("∃ mm,"):
        die(f"{what}: clause (1)'s first line is not where expected")
    i3 = find1(concl, lambda l: l.lstrip().startswith("(∀ n S, SrcN"), f"{what}: clause (3)'s first line")
    body = concl[1:i3]
    if not body[-1].rstrip("\n").endswith(") ∧"):
        die(f"{what}: clause (1)'s last line does not end `) ∧`")
    body[-1] = body[-1].rstrip("\n")[: -len(") ∧")] + "\n"
    return "".join(body)


def check_hits(name, mp, *hitss):
    for key in mp:
        for h in hitss:
            if h.get(key, 0) == 0:
                die(f"{name}: the key '{key}' maps nothing in one of its texts ({[x.get(key, 0) for x in hitss]})")


def main():
    check = "--check" in sys.argv[1:]
    r = root()
    s3_proved = lines_of(r, "s3/S3/Proved.lean")
    s3_entry = lines_of(r, "s3/S3/Entry.lean")
    tk = lines_of(r, "k7/K7/TiedProvedK.lean")
    rp = lines_of(r, "k7/K7/RouterProved.lean")
    re_ = lines_of(r, "k7/K7/RouterEntry.lean")
    m1, m2 = mapper(MAP_B1), mapper(MAP_B2)

    # ---- B1
    _, c_pr, _ = decl(s3_proved, "compile_x86_proved")
    _, c_prt, _ = decl(tk, "compile_x86_proved_tied")
    pre1, c_r1, pf1 = decl(rp, "router_triple_x86_proved_p")
    head = c_r1[0]
    if head.strip() != "RegionAt p 87 (postF f p) σ' ∧ ∃ mm,":
        die(f"router_triple_x86_proved_p's conclusion head is not R4's post: {head!r}")
    ctl1, h1o = m1(clause1_body(c_pr, "compile_x86_proved"))
    if flat(ctl1) != flat("".join(c_r1[1:])):
        die("CONTROL B1: MAP_B1 on compile_x86_proved's clause (1) does not reproduce router_triple_x86_proved_p's machine conjunct")
    t1, h1t = m1(clause1_body(c_prt, "K7.compile_x86_proved_tied"))
    check_hits("MAP_B1", MAP_B1, h1o, h1t)
    pre1 = sub("".join(pre1), "theorem router_triple_x86_proved_p ", "theorem router_triple_x86_proved_tied_p ", 1, "B1's premises")
    pf1 = sub("".join(pf1), "  have hx := S3.compile_x86_proved ", "  have hx := K7.compile_x86_proved_tied ", 1, "B1's proof")
    b1 = pre1 + head + t1.rstrip("\n") + " := by\n" + pf1

    # ---- B2
    _, c_en, _ = decl(s3_entry, "compile_entry_run")
    _, c_ent, _ = decl(tk, "compile_entry_run_tied")
    pre2, c_r2, pf2 = decl(re_, "router_entry")
    ctl2, h2o = m2("".join(c_en))
    if flat(ctl2) != flat("".join(c_r2)):
        die("CONTROL B2: MAP_B2 on compile_entry_run's conclusion does not reproduce router_entry's")
    t2, h2t = m2("".join(c_ent))
    check_hits("MAP_B2", MAP_B2, h2o, h2t)
    i2 = find1(re_, lambda l: l.startswith("theorem router_entry "), "router_entry")
    d0 = max(i for i in range(i2) if re_[i].startswith("/--"))
    if re_[d0 - 1].rstrip("\n") != "set_option maxHeartbeats 1000000 in":
        die("router_entry's set_option line does not precede its docstring")
    pre2 = sub("".join(pre2), "theorem router_entry ", "theorem router_entry_tied ", 1, "B2's premises")
    pf2 = sub("".join(pf2), "  exact S3.compile_entry_run dF F tcap ", "  exact K7.compile_entry_run_tied dF F tcap ", 1, "B2's proof")
    b2 = pre2 + t2.rstrip("\n") + " := by\n" + pf2

    text = (
        "import K7.TiedProvedK\n"
        "import K7.RouterProved\n"
        "import K7.RouterEntry\n"
        "\n"
        "/-\n"
        "  O95, E-C4 (2) at K7 (s3/EC4-TIED6-PREDICTIONS.md P3): `router_triple_x86_proved_p` and `router_entry` restated TIED,\n"
        "  beside the originals (nothing proved is edited). Each is its original's premises and proof with the one theorem its proof\n"
        "  applies replaced by its tied twin (K7/TiedProvedK.lean); each conclusion is the twin's, through the token map that\n"
        "  reproduces the original's conclusion from the untied theorem's. Generated by k7/tools/mk_routertiedproved.py. Inside\n"
        "  K7-a's rule. Not imported by K7.lean (outside the default target).\n"
        "-/\n"
        "\n"
        "namespace K7\n"
        "open VIRL1 VIRL2 VIRC VIRL3 K5\n"
        "\n"
        "/-- **router_triple_x86_proved_tied_p.** `router_triple_x86_proved_p`'s premises. For every finishing source run: the final\n"
        "store is R4's post-state, AND the machine is R3-related to a DONE word state REACHED by the word run whose memory is related\n"
        "to that final store, or to a reached OVF word state, or in RES at a reached word state with `ResWhy` (unchecked lowering). -/\n"
        + b1 +
        "\n"
        "set_option maxHeartbeats 1000000 in\n"
        "/-- **router_entry_tied.** `router_entry` with F's run matched as `K7.compile_entry_run_tied` states it: the DONE side\n"
        "reached by F's word run, its memory related to the final store. -/\n"
        + b2 +
        "\n"
        "end K7\n"
        "\n"
        "#print axioms K7.router_triple_x86_proved_tied_p\n"
        "#print axioms K7.router_entry_tied\n"
    )
    print(f"mk_routertiedproved: CONTROLS B1, B2 HOLD; MAP_B1 hits {dict(sorted(h1o.items()))} / {dict(sorted(h1t.items()))}; "
          f"MAP_B2 hits {dict(sorted(h2o.items()))} / {dict(sorted(h2t.items()))}; {text.count(chr(10))} lines", file=sys.stderr)
    if check:
        return
    with open(f"{r}/{OUT}", "x", encoding="utf-8") as f:
        f.write(text)
    print(f"mk_routertiedproved: WROTE {OUT}", file=sys.stderr)


if __name__ == "__main__":
    main()
