#!/usr/bin/env python3
"""mk_dn_item5.py — STATUS-vir row 860 P5d: splice the closed witnesses of `dn_item5` into Brownfield/DnItem5.lean, check them,
and generate the red controls attempts/DnItem5Red.lean (PREDICTIONS-MUSL-ITEM5-P5D).

Usage: mk_dn_item5.py --splice        replace the ONE `@@WITNESSES@@` in DnItem5.lean by the witnesses at D2 and D4, DERIVED
                                      from P5c's `dn1_witness_D2`/`dn1_witness_D4` text in Brownfield/GreenDn1H2.lean (the
                                      statement's TripleH conjunct taken once for e_v1 and once for e_v2; the proof's
                                      dn1_claim at dnBound becomes dn_item5 with the domain decided). Refuses unless exactly
                                      one placeholder.
       mk_dn_item5.py --check         re-derive the witnesses and confirm DnItem5.lean holds them byte for byte, with no
                                      placeholder left (`witness cmp 0` or exit 1)
       mk_dn_item5.py --red [--sites] create attempts/DnItem5Red.lean (refusing if it exists); --sites prints each predicted
                                      error site, derived from the generated text
       mk_dn_item5.py --red-check     regenerate the red file in memory and compare (`red cmp 0` or exit 1)
       mk_dn_item5.py --sites         print the sites of the existing red file

The red controls. Each mutant is a GREEN declaration's text (spliced here, never retyped) with ONE statement change:
  M1  fits1_room_mono with `room' ≤ room`   -> the copy case's `le_trans hf.1 hr` (2 goals: the next byte's 46/0 split)
  M2  DnItem5 with the domain's COPY clause  -> `dnSpec1_dom` (P5b needs the whole domain) and `dnFits1_S1` (hD.2 is True)
      replaced by True (dn_item5's proof        each fail once; the typed `have`s supply their types, so the final `exact`
      text unchanged)                           is green
  R1  dn_item5 at D1 (census T1, OVERFLOW): the domain hypothesis decided, false
  R2  dn_item5 at D3 (census T2, HANG): the same
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
P5C = os.path.join(ROOT, "Brownfield", "GreenDn1H2.lean")
SRC = os.path.join(ROOT, "Brownfield", "DnItem5.lean")
OUT = os.path.join(ROOT, "attempts", "DnItem5Red.lean")
PH = "@@WITNESSES@@"


def refuse(msg):
    print("mk_dn_item5: REFUSED, " + msg, file=sys.stderr)
    sys.exit(2)


def block(text, kind, name):
    """The declaration `<kind> <name>` through the line before the first blank line after it."""
    lines = text.split("\n")
    starts = [i for i, l in enumerate(lines) if l.startswith(kind + " " + name + " ")]
    if len(starts) != 1:
        refuse("%s %s occurs %d times" % (kind, name, len(starts)))
    i = j = starts[0]
    while lines[j].strip() != "":
        j += 1
    return "\n".join(lines[i:j])


def balanced(s):
    d = 0
    for ch in s:
        d += {"(": 1, ")": -1}.get(ch, 0)
        if d < 0:
            return False
    return d == 0


def one(s, old, new, what):
    if s.count(old) != 1:
        refuse("%s: %r occurs %d times" % (what, old, s.count(old)))
    return s.replace(old, new)


def pair_and_rest(tag):
    """From P5c's dn1_witness_<tag>: (the e_v1/e_v2 TripleH pair as text, the statement's remaining conjuncts, the proof)."""
    b = block(open(P5C, encoding="utf-8").read(), "theorem", "dn1_witness_" + tag)
    lines = b.split("\n")
    if lines[0] != "theorem dn1_witness_%s :" % tag:
        refuse("dn1_witness_%s's head line is %r" % (tag, lines[0]))
    k_eq = [i for i, l in enumerate(lines) if l.endswith(" :=")]
    k_and = [i for i, l in enumerate(lines) if l.endswith(" ∧")]
    if len(k_eq) != 1 or not k_and:
        refuse("dn1_witness_%s: %d `:=` lines, %d `∧` lines" % (tag, len(k_eq), len(k_and)))
    a = k_and[0]
    t1 = lines[1:a + 1]
    t1[-1] = t1[-1][: -len(" ∧")]
    t1s = "\n".join(t1)
    if not t1s.startswith("    TripleH ") or not balanced(t1s):
        refuse("dn1_witness_%s: the first conjunct is not one balanced TripleH" % tag)
    t2s = one(t1s, "DNJ.e_v1", "DNJ.e_v2", "dn1_witness_" + tag)
    t1l = t1s.split("\n")
    t2l = ["  " + l for l in t2s.split("\n")]
    pair = "\n".join(["    (" + t1l[0][4:]] + t1l[1:]) + " ∧\n" + "\n".join(t2l) + ")"
    rest = "\n".join(lines[a + 1:k_eq[0] + 1])
    proof = "\n".join(lines[k_eq[0] + 1:])
    proof = re.sub(r"dn1_claim _ _ _ _ _ _ _ _ _ \(DNS\.dnBound [A-Za-z0-9_.]+\) _ ", "dn_item5 _ _ _ _ _ _ _ _ _ ", proof)
    if proof.count("dn_item5 _ _ _ _ _ _ _ _ _ ") != 1 or "dn1_claim" in proof:
        refuse("dn1_witness_%s: the proof's dn1_claim application did not map once" % tag)
    proof = one(proof, "(by decide +kernel) (by decide +kernel),", "(by decide +kernel),", "dn1_witness_" + tag)
    for s in (pair, rest):
        if not balanced(s):
            refuse("dn1_witness_%s: an unbalanced piece" % tag)
    return pair, rest, proof


DOC = {
    "D2": "/-- W2 (`dn_item5`) at D2 (census T6, the plain name \"a\"): both versions' total triples at S1b's store, the domain\n"
          "  decided by the kernel; the store meets the precondition and is well formed. -/",
    "D4": "/-- W3 (`dn_item5`) at D4 (census P092: returns a length and writes a cell ≥ 128), as D2. -/",
}


def witnesses():
    out = []
    for tag in ("D2", "D4"):
        pair, rest, proof = pair_and_rest(tag)
        out.append(DOC[tag] + "\ntheorem item5_witness_%s :\n" % tag + pair + " ∧\n" + rest + "\n" + proof)
    return "\n\n".join(out)


def splice():
    text = open(SRC, encoding="utf-8").read()
    if text.count(PH) != 1:
        refuse("%s occurs %d times in %s, expected 1" % (PH, text.count(PH), SRC))
    text = text.replace(PH, witnesses())
    if "@@" in text:
        refuse("a placeholder survived")
    with open(SRC, "w", encoding="utf-8") as f:
        f.write(text)
    print("mk_dn_item5: spliced the witnesses into %s" % SRC)


def check():
    text = open(SRC, encoding="utf-8").read()
    ok = "@@" not in text and text.count(witnesses()) == 1
    print("witness cmp", "0" if ok else "1")
    if not ok:
        sys.exit(1)


def mutate(src_block, kind, old_name, new_name, old, new):
    b = one(src_block, old, new, old_name)
    b = b.replace(kind + " " + old_name + " ", kind + " " + new_name + " ", 1)
    if re.search(r"(?<![A-Za-z0-9_])" + old_name + r"(?![A-Za-z0-9_])", b):
        refuse("%s is named inside its own text" % old_name)
    return b


def red_text():
    text = open(SRC, encoding="utf-8").read()
    if "@@" in text:
        refuse("DnItem5.lean still holds a placeholder: --splice first")
    mono = block(text, "theorem", "fits1_room_mono")
    m1 = mutate(mono, "theorem", "fits1_room_mono", "m1_fits1_room_mono", "(hr : room ≤ room') :", "(hr : room' ≤ room) :")
    d = block(text, "def", "DnItem5")
    m2d = mutate(d, "def", "DnItem5", "m2_DnItem5", "    DNS.dnDom1 (msgOf base fb en) en src space →",
                 "    (DNS.dnEnds1 (msgOf base fb en) en src space = true ∧ True) →")
    t = block(text, "theorem", "dn_item5")
    m2t = mutate(t, "theorem", "dn_item5", "m2_dn_item5", "theorem dn_item5 : DnItem5 := by",
                 "theorem m2_dn_item5 : m2_DnItem5 := by")
    pair, _, _ = pair_and_rest("D2")
    rs = []
    for tag, store, cls in (("R1", "D1", "census T1, OVERFLOW"), ("R2", "D3", "census T2, HANG")):
        p = pair.replace("D2", store)
        if "D2" in p:
            refuse("%s: a D2 name survived" % tag)
        rs.append("/-- %s: dn_item5 at %s (%s): its domain hypothesis is decided false. -/\n" % (tag, store, cls)
                  + "example :\n" + p + " :=\n"
                  + "  dn_item5 _ _ _ _ _ _ _ _ _ Brownfield.DNV.pre%s.2.2.1 Brownfield.DNV.pre%s.2.2.2.1\n" % (store, store)
                  + "    Brownfield.DNV.pre%s.2.2.2.2.1 Brownfield.DNV.pre%s.2.2.2.2.2 (by decide +kernel)" % (store, store))
    head = ("/- GENERATED by brownfield/tools/mk_dn_item5.py --red from Brownfield/DnItem5.lean (STATUS-vir row 860, P5d;\n"
            "  PREDICTIONS-MUSL-ITEM5-P5D). Do not edit; regenerate. Each mutant is a green declaration's text with ONE\n"
            "  statement change (M1 room' ≤ room; M2 the domain's COPY clause replaced by True); R1 and R2 apply dn_item5\n"
            "  at stores off the domain, the domain decided false. -/\n"
            "import Brownfield.DnItem5\n\n"
            "namespace Brownfield.DNV.Item5.Red\nopen VIRC VIRL1 VIRL2\nopen Brownfield.TH (TripleH)\n")
    body = "\n\n".join(["/-- M1: fits1_room_mono with the room order reversed. -/\n" + m1,
                        "/-- M2: DnItem5 with the domain's COPY clause replaced by True. -/\n" + m2d,
                        "/-- M2: dn_item5's green proof against it. -/\n" + m2t] + rs)
    return head + "\n" + body + "\n\nend Brownfield.DNV.Item5.Red\n"


def sites(out):
    cur, found = None, []
    for k, l in enumerate(out.split("\n"), 1):
        m = re.match(r"theorem (m[12]_\w+) ", l)
        if m:
            cur = m.group(1)
        m = re.match(r"/-- (R[12]):", l)
        if m:
            cur = m.group(1)
        if cur == "m1_fits1_room_mono" and l.strip() == "| exact ⟨le_trans hf.1 hr, ih _ _ hf.2⟩":
            found.append((cur, k, l.index("exact") + 1, "exact le_trans (hr)", 2))
        if cur == "m2_dn_item5" and l.strip() == "DNS.dnSpec1_dom _ en src space hD":
            found.append((cur, k, l.index("DNS") + 1, "dnSpec1_dom (hD)", 1))
        if cur == "m2_dn_item5" and l.strip() == "dnFits1_S1 _ en src space hD.2":
            found.append((cur, k, l.index("dnFits1_S1") + 1, "dnFits1_S1 (hD.2)", 1))
        if cur in ("R1", "R2") and l.rstrip().endswith("(by decide +kernel)"):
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
        print("mk_dn_item5: wrote %s (%d lines)" % (OUT, out.count("\n")))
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
