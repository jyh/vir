#!/usr/bin/env python3
"""mk_routertiedproved_w7red.py — B2's witness at the floor (P6) and the k7 red (P7) of E-C4 (2) (s3/EC4-TIED6-PREDICTIONS.md),
with no retyped term.

  k7/probes/RouterEntryTiedWit.lean   k7/probes/RouterEntryWit.lean (row 680's W7: one closed program P7 holding dF's checked
      code, F's unchecked code, the entry loop and F's call) verbatim, with `import K7.RouterTiedProved` added, and `wW7T`
      (wW7's definition with `router_entry` -> `router_entry_tied`, its docstring's name too) inserted after wW7, inside the same
      section; `#print axioms K7.KW.wW7T` appended. The application with every premise discharged: the floor P6 predicts.
  k7/attempts/RouterTiedProvedRed.lean  K7/TiedProvedK.lean's body with `compile_x86_proved_tied`'s clause (1) memory relation
      moved to the INITIAL store (its one occurrence of `Layout σ' lay ∧ MemRel lay σ' m')` in that theorem), followed by
      K7/RouterTiedProved.lean's body (its import of K7.TiedProvedK dropped; its other imports kept). The moved theorem's proof
      and B1 (which applies it) should red; A2, A4 and B2 should not.
Every cut and replacement must hit its expected count; any count off is REFUSED. Outputs are opened 'x'.
Usage: python3 k7/tools/mk_routertiedproved_w7red.py [--check]
"""
import subprocess
import sys

OUT_W = "k7/probes/RouterEntryTiedWit.lean"
OUT_R = "k7/attempts/RouterTiedProvedRed.lean"


def die(msg):
    sys.exit(f"mk_routertiedproved_w7red: REFUSED: {msg}")


def root():
    return subprocess.run(["git", "rev-parse", "--show-toplevel"], check=True, capture_output=True).stdout.decode().strip()


def read(r, p):
    with open(f"{r}/{p}", encoding="utf-8") as f:
        return f.read()


def sub(text, old, new, n, what):
    k = text.count(old)
    if k != n:
        die(f"{what}: '{old[:70]}' occurs {k} times, expected {n}")
    return text.replace(old, new)


def main():
    check = "--check" in sys.argv[1:]
    r = root()
    ew = read(r, "k7/probes/RouterEntryWit.lean")
    tk = read(r, "k7/K7/TiedProvedK.lean")
    rtp = read(r, "k7/K7/RouterTiedProved.lean")

    # ---- the witness
    w = sub(ew, "import K7.RouterEntry\n", "import K7.RouterEntry\nimport K7.RouterTiedProved\n", 1, "RouterEntryWit's import")
    i = w.index("/-- **wW7.** ")
    j = w.index("\nend router\n", i)
    blk = w[i:j]
    if blk.count("def wW7 := router_entry ") != 1:
        die("wW7's block is not one definition of router_entry")
    t = sub(blk, "/-- **wW7.** `K7.router_entry`,", "/-- **wW7T.** `K7.router_entry_tied`,", 1, "wW7T's docstring")
    t = sub(t, "def wW7 := router_entry ", "def wW7T := router_entry_tied ", 1, "wW7T's head")
    w = w[:j] + "\n" + t + w[j:]
    w = sub(w, "#print axioms K7.KW.wW7\n", "#print axioms K7.KW.wW7\n#print axioms K7.KW.wW7T\n", 1, "the axiom line")

    # ---- the red
    a1s = tk.index("theorem compile_x86_proved_tied ")
    a1e = tk.index("theorem compile_x86_provedS_tied ")
    a1 = tk[a1s:a1e]
    a1m = sub(a1, "Layout σ' lay ∧ MemRel lay σ' m')", "Layout σ' lay ∧ MemRel lay σ m')", 1, "the red's one move")
    tkm = tk[:a1s] + a1m + tk[a1e:]
    tk_imports = [l for l in tkm.splitlines(keepends=True) if l.startswith("import ")]
    if len(tk_imports) != 4:
        die(f"TiedProvedK has {len(tk_imports)} imports, expected 4")
    tk_body = "".join(l for l in tkm.splitlines(keepends=True) if not l.startswith("import "))
    rtp_lines = rtp.splitlines(keepends=True)
    rtp_imports = [l for l in rtp_lines if l.startswith("import ")]
    if rtp_imports[0] != "import K7.TiedProvedK\n" or len(rtp_imports) != 3:
        die("RouterTiedProved's imports are not K7.TiedProvedK and two others")
    rtp_body = "".join(l for l in rtp_lines if not l.startswith("import "))
    head = ("-- RED CONTROL (s3/EC4-TIED6-PREDICTIONS.md P7), by k7/tools/mk_routertiedproved_w7red.py: K7/TiedProvedK.lean with\n"
            "-- compile_x86_proved_tied's clause (1) memory relation at the INITIAL store σ, then K7/RouterTiedProved.lean. Expected:\n"
            "-- EXIT=1, errors only in compile_x86_proved_tied's proof and in router_triple_x86_proved_tied_p (sites pinned in the\n"
            "-- commit that adds this file, before its build).\n")
    red = head + "".join(tk_imports) + "".join(rtp_imports[1:]) + tk_body + "\n" + rtp_body

    print(f"mk_routertiedproved_w7red: witness {w.count(chr(10))} lines (RouterEntryWit {ew.count(chr(10))}); red "
          f"{red.count(chr(10))} lines (one move)", file=sys.stderr)
    if check:
        return
    for p, txt in ((OUT_W, w), (OUT_R, red)):
        with open(f"{r}/{p}", "x", encoding="utf-8") as f:
            f.write(txt)
        print(f"mk_routertiedproved_w7red: WROTE {p}", file=sys.stderr)


if __name__ == "__main__":
    main()
