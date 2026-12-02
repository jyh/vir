#!/usr/bin/env python3
"""split_block_cv.py TERMFILE BLOCK N — the suffix of T's block BLOCK after its first N bindings, as Lean `Code` text.

Reads T's generated term (line 14 of the TL file: the body), finds the block (the then-arm of
`.ite (.prim .eq [(.fst (.var 0)), (.const (.int BLOCK))])`), walks N letOp/letE bindings, and prints:
  - LIVE: the suffix's free outer indices (0 = the most recent binding), each with the step that bound it
    (step s < N is binding s; index N is the block's state, N+1 the dispatcher's fix atom);
  - TEXT: the suffix with every free index renumbered to its position in LIVE (bound indices untouched).
The renumbered text is NOT T's bytes; it is checked where it is used (the bridge `exact` must close).
Refuses (rc 2) on a binder form it does not handle inside the suffix (.lam, .fix, .case, .ite)."""
import sys

# the body is the line after `def <name>_body : Code :=` (row 588: adler's TL file has a shorter header than crc32's, whose body
# was line 14, the index this tool first hard-coded; crc32's outputs are byte-identical under this lookup)
_lines = open(sys.argv[1], encoding="utf-8").read().split("\n")
_defs = [i for i, l in enumerate(_lines) if l.startswith("def ") and l.endswith("_body : Code :=")]
if len(_defs) != 1:
    sys.exit("split_block_cv: REFUSED, %d `def …_body : Code :=` lines in %s" % (len(_defs), sys.argv[1]))
src = _lines[_defs[0] + 1]
k_block, n_bind = int(sys.argv[2]), int(sys.argv[3])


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


tree, _ = parse(src, src.index("("))
guard = "(.prim .eq [(.fst (.var 0)), (.const (.int %d))])" % k_block


def find(n):
    if isinstance(n, str):
        return None
    kind, items = n
    if kind == "(" and items and items[0] == ".ite" and show(items[1]) == guard:
        return items[2]
    for x in items:
        r = find(x)
        if r is not None:
            return r
    return None


b = find(tree)
if b is None:
    sys.exit("split_block_cv: REFUSED, block %d not found" % k_block)
for s in range(n_bind):
    head = b[1][0]
    if head == ".letOp":
        b = b[1][3]
    elif head == ".letE":
        b = b[1][2]
    else:
        sys.exit("split_block_cv: REFUSED, binding %d is %s, not a letOp/letE" % (s, head))

free = set()


def collect(n, d):
    """Free outer indices of n at internal binder depth d."""
    if isinstance(n, str):
        return
    kind, items = n
    if kind == "(" and items:
        h = items[0]
        if h in (".lam", ".fix", ".case", ".ite"):
            sys.exit("split_block_cv: REFUSED, %s inside the suffix" % h)
        if h == ".var":
            m = int(items[1])
            if m >= d:
                free.add(m - d)
            return
        if h == ".letOp":
            collect(items[1], d)
            collect(items[2], d)
            collect(items[3], d + 1)
            return
        if h == ".letE":
            collect(items[1], d)
            collect(items[2], d + 1)
            return
    for x in items:
        collect(x, d)


collect(b, 0)
live = sorted(free)
new = {j: i for i, j in enumerate(live)}


def renum(n, d):
    if isinstance(n, str):
        return n
    kind, items = n
    if kind == "(" and items:
        h = items[0]
        if h == ".var":
            m = int(items[1])
            return (kind, [".var", str(m if m < d else d + new[m - d])])
        if h == ".letOp":
            return (kind, [h, renum(items[1], d), renum(items[2], d), renum(items[3], d + 1)])
        if h == ".letE":
            return (kind, [h, renum(items[1], d), renum(items[2], d + 1)])
    return (kind, [renum(x, d) for x in items])


def binder_of(j):
    return ("binding %d" % (n_bind - 1 - j)) if j < n_bind else ("state" if j == n_bind else ("fix atom" if j == n_bind + 1 else "?"))


print("LIVE " + " ".join("%d:%s" % (j, binder_of(j).replace(" ", "")) for j in live))
print("TEXT " + show(renum(b, 0)))
