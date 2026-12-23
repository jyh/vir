#!/usr/bin/env python3
"""split_block_path.py TERMFILE BLOCK PATH — the suffix of T's block BLOCK at PATH, as Lean `Code` text (row 801 arm B).

split_block_cv.py walks a block's SPINE only and refuses every `.ite` but the poison join's. A block of the c-ares whole's back
(46, 51) opens with a guard (`.ite` at the spine's head: the movechk probe's in-range test) and holds T's `--gep-chain` joins
(`.letE (.ite …) rest`), so a cut inside it needs a PATH through the guards:
  PATH is comma-separated segments, each either
    N  — walk N spine bindings (`.letOp` binds one; `.letE` binds one, whatever its bound term, a join's `.ite` included);
    T  — enter the THEN arm of the `.ite` at the spine's head (binds nothing);
    E  — enter its ELSE arm.
  e.g. `E,6` is the guard's else arm after 6 bindings; `E,19,E` the else arm of the guard that ends that arm.
Prints, as split_block_cv.py does:
  - PATH: the path walked, with each spine binding's kind (`letOp:<op>`, `letE:ret`, `letE:join`);
  - LIVE: the suffix's free outer indices, each with what bound it (`binding s` for the s-th binding walked, 0-based along the path;
    `state` = the block's state; `fixatom` = the dispatcher's fix atom), and for a binding its KIND;
  - TEXT: the suffix with every free index renumbered to its position in LIVE (bound indices untouched).
Inside the suffix `.ite` is accepted anywhere (it binds nothing; both arms are walked for free indices); `.lam`, `.fix`, `.case` are
refused (rc 2). The renumbered text is NOT T's bytes; it is checked where it is used (the bridge `exact` must close).
`--selftest` drives its refusal and renumbering arms on a small term and prints the count."""
import sys


def parse(s, i):
    open_c, close_c = s[i], {"(": ")", "[": "]"}[s[i]]
    j, items, tok = i + 1, [], ""
    while s[j] != close_c:
        c = s[j]
        if c in "([":
            if tok.strip():
                items.append(tok.strip())
                tok = ""
            node, j = parse(s, j)
            items.append(node)
            continue
        if c == " " or (open_c == "[" and c == ","):
            if tok.strip():
                items.append(tok.strip())
            tok = ""
        else:
            tok += c
        j += 1
    if tok.strip():
        items.append(tok.strip())
    return (open_c, items), j + 1


def show(n):
    if isinstance(n, str):
        return n
    kind, items = n
    if kind == "(":
        return "(" + " ".join(show(x) for x in items) + ")"
    return "[" + ", ".join(show(x) for x in items) + "]"


class Refused(Exception):
    pass


def head(n):
    return None if isinstance(n, str) or not n[1] else n[1][0]


def find_block(tree, k):
    guard = "(.prim .eq [(.fst (.var 0)), (.const (.int %d))])" % k
    stack = [tree]
    while stack:
        n = stack.pop()
        if isinstance(n, str):
            continue
        kind, items = n
        if kind == "(" and items and items[0] == ".ite" and show(items[1]) == guard:
            return items[2]
        stack.extend(reversed(items))
    raise Refused("block %d not found" % k)


def walk_path(b, path):
    """Follow PATH from block body b. Returns (suffix, kinds): kinds[s] is the s-th spine binding's kind."""
    kinds = []
    for seg in [x.strip() for x in path.split(",") if x.strip()]:
        if seg in ("T", "E"):
            if head(b) != ".ite":
                raise Refused("segment %s at %s, not an .ite" % (seg, head(b)))
            b = b[1][2] if seg == "T" else b[1][3]
            continue
        if not seg.isdigit():
            raise Refused("segment %r is neither N, T nor E" % seg)
        for _ in range(int(seg)):
            h = head(b)
            if h == ".letOp":
                kinds.append("letOp:" + show(b[1][1]))
                b = b[1][3]
            elif h == ".letE":
                bound = b[1][1]
                bh = head(bound)
                kinds.append("letE:join" if bh == ".ite" else ("letE:ret" if bh == ".ret" else "letE:" + str(bh)))
                b = b[1][2]
            else:
                raise Refused("binding %d is %s, not a letOp/letE" % (len(kinds), h))
    return b, kinds


def collect(n, d, free):
    """Free outer indices of n at internal binder depth d."""
    if isinstance(n, str):
        return
    kind, items = n
    if kind == "(" and items:
        h = items[0]
        if h in (".lam", ".fix", ".case"):
            raise Refused("%s inside the suffix" % h)
        if h == ".var":
            m = int(items[1])
            if m >= d:
                free.add(m - d)
            return
        if h == ".letOp":
            collect(items[1], d, free)
            collect(items[2], d, free)
            collect(items[3], d + 1, free)
            return
        if h == ".letE":
            collect(items[1], d, free)
            collect(items[2], d + 1, free)
            return
    for x in items:
        collect(x, d, free)


def renum(n, d, new):
    if isinstance(n, str):
        return n
    kind, items = n
    if kind == "(" and items:
        h = items[0]
        if h == ".var":
            m = int(items[1])
            return (kind, [".var", str(m if m < d else d + new[m - d])])
        if h == ".letOp":
            return (kind, [h, renum(items[1], d, new), renum(items[2], d, new), renum(items[3], d + 1, new)])
        if h == ".letE":
            return (kind, [h, renum(items[1], d, new), renum(items[2], d + 1, new)])
    return (kind, [renum(x, d, new) for x in items])


def split(src, k, path):
    tree, _ = parse(src, src.index("("))
    b = find_block(tree, k)
    suffix, kinds = walk_path(b, path)
    n = len(kinds)
    free = set()
    collect(suffix, 0, free)
    live = sorted(free)
    new = {j: i for i, j in enumerate(live)}

    def binder_of(j):
        if j < n:
            s = n - 1 - j
            return "binding%d[%s]" % (s, kinds[s])
        return "state" if j == n else ("fixatom" if j == n + 1 else "?")

    return kinds, ["%d:%s" % (j, binder_of(j)) for j in live], show(renum(suffix, 0, new))


def body_of(path):
    lines = open(path, encoding="utf-8").read().split("\n")
    defs = [i for i, l in enumerate(lines) if l.startswith("def ") and l.endswith("_body : Code :=")]
    if len(defs) != 1:
        raise Refused("%d `def …_body : Code :=` lines in %s" % (len(defs), path))
    return lines[defs[0] + 1]


def selftest():
    # block 7: guard; else arm: letOp (binds), a join letE, then a ret reading the state (index 2 at depth 2) and the op (index 1)
    src = ("(.ite (.prim .eq [(.fst (.var 0)), (.const (.int 7))]) "
           "(.ite (.prim .eq [(.var 0), (.const (.int 0))]) (.ret (.var 1)) "
           "(.letOp .load [(.var 0), (.const (.int 1))] (.letE (.ite (.var 0) (.ret (.const (.int 0))) (.ret (.var 2))) "
           "(.ret (.pair (.var 2) (.var 1)))))) (.ret (.var 0)))")
    arms = []

    def arm(name, ok):
        arms.append((name, ok))

    k, live, text = split(src, 7, "E,2")
    arm("walks E then 2 bindings", k == ["letOp:.load", "letE:join"])
    arm("LIVE is binding 0 and the state", live == ["1:binding0[letOp:.load]", "2:state"])
    arm("renumbers 1->0, 2->1", text == "(.ret (.pair (.var 1) (.var 0)))")
    k, live, text = split(src, 7, "T")
    arm("T arm reads index 1 = fix atom", live == ["1:fixatom"] and text == "(.ret (.var 0))")
    k, live, text = split(src, 7, "E,1")
    arm("a join's arms are walked for free indices", live == ["0:binding0[letOp:.load]", "1:state", "2:fixatom"])
    for bad, why in (("E,3", "past the spine"), ("2", "N at an .ite"), ("E,T", "T at a letOp"), ("X", "bad segment")):
        try:
            split(src, 7, bad)
            arm("refuses " + why, False)
        except Refused:
            arm("refuses " + why, True)
    try:
        split(src, 9, "E")
        arm("refuses a missing block", False)
    except Refused:
        arm("refuses a missing block", True)
    try:
        split(src.replace("(.ret (.pair (.var 2) (.var 1)))", "(.lam (.var 0))"), 7, "E,2")
        arm("refuses .lam in the suffix", False)
    except Refused:
        arm("refuses .lam in the suffix", True)
    bad = [a for a, ok in arms if not ok]
    for a, ok in arms:
        print(("PASS " if ok else "FAIL ") + a)
    print("selftest: %d of %d arms pass" % (len(arms) - len(bad), len(arms)))
    return 0 if not bad else 1


def main(argv):
    if argv[1:2] == ["--selftest"]:
        return selftest()
    if len(argv) != 4:
        print(__doc__)
        return 2
    sys.setrecursionlimit(100000)
    try:
        kinds, live, text = split(body_of(argv[1]), int(argv[2]), argv[3])
    except Refused as e:
        print("split_block_path: REFUSED, %s" % e, file=sys.stderr)
        return 2
    print("PATH " + argv[3] + " " + " ".join("%d:%s" % (i, x) for i, x in enumerate(kinds)))
    print("LIVE " + " ".join(live))
    print("TEXT " + text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
