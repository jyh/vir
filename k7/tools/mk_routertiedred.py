#!/usr/bin/env python3
"""mk_routertiedred.py — the red control of E-C4 (2) (k7/EC4-TIED-PREDICTIONS.md T5): k7/attempts/RouterTiedRed.lean.

K7/RouterTied.lean with ONE change: in router_x86_tied's statement (only), clause (1)'s memory relation is moved from the final
store σ' to the INITIAL store σ (`MemRel scaleLay σ' m'` -> `MemRel scaleLay σ m'`), plus a two-line comment on top. The tie is
then false as stated: its proof (`exact K7.compile_x86_tied …`) must fail, and so must router_triple_x86_tied_p, which reads
clause (1) at σ'. router_triple_x86_tied applies the unchanged _tied_p and must not fail.
Prints the PREDICTED error lines, derived from the file it writes. Output opened 'x'. --check writes nothing.
(2026-12-08, a non-author read of jyh/vir#134, NOTE 2, taken: "The tie is then false as stated" above says more than the red
measures. Its two errors are a "Type mismatch" (:52) and an "Application type mismatch" (:85): the moved statement is not what
the proof gives, which shows the proof is checked against that statement; it does not show the initial-store form false.)
"""
import subprocess
import sys

SRC = "k7/K7/RouterTied.lean"
OUT = "k7/attempts/RouterTiedRed.lean"
OLD = "        Layout σ' scaleLay ∧ MemRel scaleLay σ' m') ∨\n"
NEW = "        Layout σ' scaleLay ∧ MemRel scaleLay σ m') ∨\n"
TOP = ("-- RED CONTROL (k7/EC4-TIED-PREDICTIONS.md T5), by k7/tools/mk_routertiedred.py: K7/RouterTied.lean with router_x86_tied's\n"
       "-- clause (1) memory relation at the INITIAL store σ. Expected: EXIT=1, errors only at router_x86_tied and router_triple_x86_tied_p.\n")


def die(m):
    sys.exit(f"mk_routertiedred: REFUSED: {m}")


def main():
    root = subprocess.run(["git", "rev-parse", "--show-toplevel"], check=True, capture_output=True).stdout.decode().strip()
    ls = open(f"{root}/{SRC}", encoding="utf-8").read().splitlines(keepends=True)
    t1 = [i for i, l in enumerate(ls) if l.startswith("theorem router_x86_tied ")]
    t2 = [i for i, l in enumerate(ls) if l.startswith("theorem router_triple_x86_tied_p ")]
    if len(t1) != 1 or len(t2) != 1:
        die("the two theorems are not found once each")
    hits = [i for i, l in enumerate(ls) if l == OLD]
    if len(hits) != 3:
        die(f"{len(hits)} clause-(1) memory lines, expected 3 (one per theorem)")
    first = [i for i in hits if t1[0] < i < t2[0]]
    if len(first) != 1:
        die("router_x86_tied's clause-(1) memory line is not found once")
    out = list(ls)
    out[first[0]] = NEW
    out = [TOP] + out
    if sum(1 for a, b in zip(ls, out[1:]) if a != b) != 1:
        die("more than one line changed")
    text = "".join(out)
    ex = [i + 1 for i, l in enumerate(text.splitlines()) if l.lstrip().startswith("exact K7.compile_x86_tied ")]
    rf = [i + 1 for i, l in enumerate(text.splitlines()) if l.lstrip().startswith("refine ⟨?_, (router_x86_tied ")]
    if len(ex) != 1 or len(rf) != 1:
        die("the two predicted sites are not found once each")
    print(f"mk_routertiedred: changed {SRC} line {first[0] + 1} (σ' -> σ); PREDICTED red sites in {OUT}: :{ex[0]} "
          f"(router_x86_tied's exact) and :{rf[0]} (router_triple_x86_tied_p's refine); 2 errors, EXIT=1", file=sys.stderr)
    if "--check" in sys.argv[1:]:
        return
    with open(f"{root}/{OUT}", "x", encoding="utf-8") as f:
        f.write(text)
    print(f"mk_routertiedred: WROTE {OUT}", file=sys.stderr)


if __name__ == "__main__":
    main()
