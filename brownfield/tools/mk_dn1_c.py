#!/usr/bin/env python3
"""mk_dn1_c.py — STATUS-vir row 860 P5c: splice v1.1.1's closed entry into Brownfield/GreenDn1H2.lean, check it, and generate
the red controls attempts/Dn1CRed.lean (PREDICTIONS-MUSL-ITEM5-P5C).

Usage: mk_dn1_c.py --splice        replace the ONE `@@ENTRY@@` in GreenDn1H2.lean by tools/splice_entry_cv.py's stdout for
                                   Brownfield/TL_dn_expand_mcvj.lean (refuses unless exactly one placeholder)
       mk_dn1_c.py --check         re-run splice_entry_cv.py and confirm `eDn1_eq`'s right-hand side is its output, byte for
                                   byte, with no placeholder left (prints `entry cmp 0` or exits 1)
       mk_dn1_c.py --red [--sites] create attempts/Dn1CRed.lean (refusing if it exists); --sites prints each predicted error
                                   site, derived from the generated text
       mk_dn1_c.py --red-check     regenerate the red file in memory and compare (`red cmp 0` or exit 1)

The red controls. Each mutant is walk6's GREEN text (spliced here, never retyped) with ONE statement change:
  M1  `hroom : room ≤ Ld + 1`            -> the copy loop's bound D ≤ Ld fails: the last copied cell may be one past dest
  M2  the COPY clause against `cap`      -> the same bound fails: v1.1.1's own test (b + 1 ≤ cap) does not keep the copy
      (`fits1 … cap cap`), not `room`       inside dest; this is CVE-2014-3484's shape, read as a proof obligation
  R1  dnFitsS1 at D1 (census T1, OVERFLOW) at v1.1.2's bound, decided: false
  R2  dnSpec1 at D3 (census HANG) at v1.1.2's bound ends (`isSome`), decided: false
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TL = os.path.join(ROOT, "Brownfield", "TL_dn_expand_mcvj.lean")
SRC = os.path.join(ROOT, "Brownfield", "GreenDn1H2.lean")
OUT = os.path.join(ROOT, "attempts", "Dn1CRed.lean")
EQ_HEAD = "theorem eDn1_eq (base dest en src space : Int) : DNR.eD (DNJ.e_v1 en src space) base dest ="


def refuse(msg):
    print("mk_dn1_c: REFUSED, " + msg, file=sys.stderr)
    sys.exit(2)


def entry():
    r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "splice_entry_cv.py"), TL, "dn_expand_mcvj", "FatDn1",
                        "end=en", "src=src", "space=space", "--", "base=base", "dest=dest"],
                       capture_output=True, text=True)
    e = r.stdout.strip("\n")
    if r.returncode != 0 or not e or "\n" in e:
        refuse("splice_entry_cv.py rc %d, %d stdout lines" % (r.returncode, len(r.stdout.splitlines())))
    return e


def splice():
    text = open(SRC, encoding="utf-8").read()
    n = text.count("@@ENTRY@@")
    if n != 1:
        refuse("@@ENTRY@@ occurs %d times in %s, expected 1" % (n, SRC))
    text = text.replace("@@ENTRY@@", entry())
    if "@@" in text:
        refuse("a placeholder survived")
    with open(SRC, "w", encoding="utf-8") as f:
        f.write(text)
    print("mk_dn1_c: spliced the entry into %s" % SRC)


def check():
    lines = open(SRC, encoding="utf-8").read().split("\n")
    if any("@@" in l for l in lines):
        print("entry cmp 1 (a placeholder is left)")
        sys.exit(1)
    k = [i for i, l in enumerate(lines) if l == EQ_HEAD]
    if len(k) != 1:
        refuse("eDn1_eq's head occurs %d times" % len(k))
    want = "    " + entry() + " := rfl"
    ok = lines[k[0] + 1] == want
    print("entry cmp", "0" if ok else "1")
    if not ok:
        sys.exit(1)


def block(text, name):
    """The declaration `theorem <name>` through the line before the first blank line after it."""
    lines = text.split("\n")
    starts = [i for i, l in enumerate(lines) if l.startswith("theorem " + name + " ")]
    if len(starts) != 1:
        refuse("theorem %s occurs %d times" % (name, len(starts)))
    i = j = starts[0]
    while lines[j].strip() != "":
        j += 1
    return "\n".join(lines[i:j])


def mutate(src_block, old_name, new_name, old, new):
    if src_block.count(old) != 1:
        refuse("%s: the anchor %r occurs %d times" % (old_name, old, src_block.count(old)))
    b = src_block.replace(old, new)
    b = b.replace("theorem " + old_name + " ", "theorem " + new_name + " ", 1)
    if re.search(r"(?<![A-Za-z0-9_])" + old_name + r"(?![A-Za-z0-9_])", b):
        refuse("%s is named inside its own text" % old_name)
    return b


def red_text():
    w = block(open(SRC, encoding="utf-8").read(), "walk6")
    m1 = mutate(w, "walk6", "m1_walk6", "(hroom : room ≤ (Ld : Int)) :", "(hroom : room ≤ (Ld : Int) + 1) :")
    m2 = mutate(w, "walk6", "m2_walk6", "DNS.fits1 (msgOf base fb en) en cap room n p out = true →",
                "DNS.fits1 (msgOf base fb en) en cap cap n p out = true →")
    r1 = ("/-- R1: D1 (census T1, OVERFLOW) is outside v1.1.1's own COPY clause at v1.1.2's bound: decided false. -/\n"
          "example : dnFitsS1 (msgOf DNW.bBD1 (SRW.byteAt DNW.bBD1 DNW.msgD1) DNW.endD1) DNW.endD1 DNW.srcD1 DNW.spaceD1\n"
          "    (DNS.dnBound DNW.endD1) = true := by decide +kernel")
    r2 = ("/-- R2: at D3 (census HANG) v1.1.1's spec does not end within v1.1.2's bound: decided false. -/\n"
          "example : (DNS.dnSpec1 (msgOf DNW.bBD3 (SRW.byteAt DNW.bBD3 DNW.msgD3) DNW.endD3) DNW.endD3 DNW.srcD3 DNW.spaceD3\n"
          "    (DNS.dnBound DNW.endD3)).isSome = true := by decide +kernel")
    head = ("/- GENERATED by brownfield/tools/mk_dn1_c.py --red from Brownfield/GreenDn1H2.lean (STATUS-vir row 860, P5c;\n"
            "  PREDICTIONS-MUSL-ITEM5-P5C). Do not edit; regenerate. Each mutant is walk6's green text with ONE statement\n"
            "  change (M1 room ≤ Ld + 1, M2 the COPY clause against cap); R1 and R2 decide a hypothesis false at a store. -/\n"
            "import Brownfield.GreenDn1H2\n\n"
            "namespace Brownfield.DNV.One.Red\nopen VIRC VIRL1 VIRL2\nopen Brownfield.TH (TripleH)\n")
    body = "\n\n".join(["/-- M1: walk6 with room ≤ Ld + 1. -/\n" + m1,
                        "/-- M2: walk6 with the COPY clause against cap, not room. -/\n" + m2, r1, r2])
    return head + "\n" + body + "\n\nend Brownfield.DNV.One.Red\n"


def sites(out):
    cur, found = None, []
    for k, l in enumerate(out.split("\n"), 1):
        m = re.match(r"theorem (m[12]_walk6) ", l)
        if m:
            cur = m.group(1)
        if l.startswith("/-- R1:"):
            cur = "R1"
        if l.startswith("/-- R2:"):
            cur = "R2"
        if cur in ("m1_walk6", "m2_walk6") and "(hDL := by omega)" in l:
            found.append((cur, k, l.index("(hDL := by omega)") + 1, "omega (hDL)", 1))
        if cur in ("R1", "R2") and l.rstrip().endswith(":= by decide +kernel"):
            found.append((cur, k, l.index("decide") + 1, "decide", 1))
    for s in found:
        print("SITE %s line %d col %d (1-based) tactic %s errors %d" % s)
    print("SITES", len(found), "ERRORS", sum(s[4] for s in found))


def main(argv):
    if argv[1:] == ["--splice"]:
        splice()
    elif argv[1:] == ["--check"]:
        check()
    elif argv[1:2] == ["--red"] and set(argv[2:]) <= {"--sites"}:
        out = red_text()
        with open(OUT, "x", encoding="utf-8") as f:   # never over an existing file; regenerate with --red-check
            f.write(out)
        print("mk_dn1_c: wrote %s (%d lines)" % (OUT, out.count("\n")))
        if "--sites" in argv:
            sites(out)
    elif argv[1:] == ["--red-check"]:
        out = red_text()
        cur = open(OUT, encoding="utf-8").read()
        print("red cmp", "0" if cur == out else "1")
        if cur != out:
            sys.exit(1)
    elif argv[1:] == ["--sites"]:
        sites(open(OUT, encoding="utf-8").read())
    else:
        print(__doc__)
        sys.exit(2)


if __name__ == "__main__":
    main(sys.argv)
