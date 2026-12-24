#!/usr/bin/env python3
"""base_census.py ROOT OUTDIR  (row 1145; reads texts, runs no Lean)

ROOT is the brownfield/ directory of a checkout. Reads the import closure (inside Brownfield.*) of the
two-pass files, splits each file into declarations, and counts which declarations in the dependency
closure of the two-pass files
  LIT    write the writers' base as the literal 0x200000000000,
  CONST  name the constant Brownfield.S2BRan.base,
  PARAM  take a binder called `base`,
and which reach the checked writer's program (S2BRanE.PR / CR), the unchecked writer's (S2BRanH.PRu / CRu),
the count's (S2BRanK.PKr / CKr), and the structure `Called`.

LIMITS, printed with the verdicts: names are resolved from the TEXT (namespaces, opens, the file's own
names first); a name made by a macro or a structure field is not a declaration here; a local binder that
has a declaration's short name is read as that declaration unless it is `base`; `open … in` and
`open … hiding` are not handled (counted and printed). Declarations of files outside Brownfield/ are not read.
"""
import os, re, sys, collections

ROOT, OUT = sys.argv[1], sys.argv[2]
START = ["Brownfield.S2B.TwoPassImageOnly", "Brownfield.S2B.TwoPassCodeAt", "Brownfield.S2B.TwoPassFrame"]
TARGET_FILES = ["TwoPass", "TwoPassCode", "TwoPassCodeAt", "TwoPassFrame", "TwoPassImage", "TwoPassImageOnly"]
LIT = "0x200000000000"
BASE = "Brownfield.S2BRan.base"
MARKS = {"chk": ["Brownfield.S2BRanE.PR", "Brownfield.S2BRanE.CR"],
         "unc": ["Brownfield.S2BRanH.PRu", "Brownfield.S2BRanH.CRu"],
         "cnt": ["Brownfield.S2BRanK.PKr", "Brownfield.S2BRanK.CKr"],
         "called": ["Brownfield.S2BRan.Called"]}

def strip_comments(t):
    out, i, depth, n = [], 0, 0, len(t)
    while i < n:
        if t.startswith("/-", i):
            depth += 1; out.append("  "); i += 2; continue
        if depth and t.startswith("-/", i):
            depth -= 1; out.append("  "); i += 2; continue
        if depth:
            out.append("\n" if t[i] == "\n" else " "); i += 1; continue
        if t.startswith("--", i):
            while i < n and t[i] != "\n":
                out.append(" "); i += 1
            continue
        if t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            out.append('"' + " " * (j - i - 1) + '"'); i = j + 1; continue
        out.append(t[i]); i += 1
    return "".join(out)

def path_of(mod):
    return os.path.join(ROOT, *mod.split(".")) + ".lean"

# 1. the import closure inside Brownfield.*
files, todo, outside = {}, list(START), set()
while todo:
    m = todo.pop()
    if m in files:
        continue
    p = path_of(m)
    if not os.path.exists(p):
        outside.add(m); continue
    raw = open(p, encoding="utf-8").read()
    files[m] = raw
    for im in re.findall(r"^import\s+(\S+)", raw, re.M):
        if im.startswith("Brownfield."):
            todo.append(im)
        else:
            outside.add(im)

ID = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|inductive|instance|example|class|opaque|axiom)\b\s*(" + ID + r")?")
BOUND = re.compile(r"^(namespace|section|end|open|variable|set_option|#print|#eval|#check|macro|syntax|attribute|universe|notation|local|scoped)\b")
BINDER = re.compile(r"[\(\{\[⦃]\s*(?:[\w'!?]+\s+)*base(?:\s+[\w'!?]+)*\s*:(?!=)")

decls = {}          # full name -> dict
by_short = collections.defaultdict(set)
unhandled_open = 0
order = []
for mod, raw in sorted(files.items()):
    text = strip_comments(raw)
    lines = text.split("\n")
    stack = []      # (kind, name, opens_whole, opens_sel, var_base)
    cur = None
    def ns():
        return ".".join(s[1] for s in stack if s[0] == "namespace")
    def scope():
        whole, sel, vb = [], [], False
        for s in stack:
            whole += s[2]; sel += s[3]; vb = vb or s[4]
        return whole, sel, vb
    top = ["file", "", [], [], False]
    stack.append(top)
    def close():
        global cur
        cur = None
    for ln, line in enumerate(lines, 1):
        m = DECL.match(line)
        if m:
            kind, name = m.group(1), m.group(2)
            full = (ns() + "." if ns() else "") + (name or "_example_%s_%d" % (mod.split(".")[-1], ln))
            if kind in ("example", "instance") and not name:
                full = (ns() + "." if ns() else "") + "_%s_%s_%d" % (kind, mod.split(".")[-1], ln)
            whole, sel, vb = scope()
            cur = {"name": full, "kind": kind, "mod": mod, "line": ln, "body": [line], "ns": ns(),
                   "whole": list(whole), "sel": list(sel), "varbase": vb}
            if full in decls:
                full = full + "@%s:%d" % (mod.split(".")[-1], ln); cur["name"] = full
            decls[full] = cur; order.append(full)
            by_short[full.split("@")[0].split(".")[-1]].add(full)
            continue
        b = BOUND.match(line)
        if b:
            w = b.group(1)
            if w == "namespace":
                stack.append(["namespace", line.split()[1], [], [], False]); cur = None
            elif w == "section":
                stack.append(["section", "", [], [], False]); cur = None
            elif w == "end":
                if len(stack) > 1:
                    stack.pop()
                cur = None
            elif w == "open":
                rest = line[4:].strip()
                if " in" in (" " + rest + " ")[-4:] or "hiding" in rest or "renaming" in rest:
                    unhandled_open += 1
                else:
                    for g in re.finditer(r"(" + ID + r")\s*(\(([^)]*)\))?", rest):
                        if g.group(3) is not None:
                            stack[-1][3].append((g.group(1), g.group(3).split()))
                        else:
                            stack[-1][2].append(g.group(1))
                cur = None
            elif w == "variable":
                if BINDER.search(line):
                    stack[-1][4] = True
                cur = None
            elif w == "set_option":
                cur = None
            else:
                cur = None
            continue
        if cur is not None:
            cur["body"].append(line)

TOK = re.compile(r"(?<![\w'.!?])" + ID)

def resolve(tok, d):
    """full names that tok can mean in d's scope: the innermost namespace first, then the opens."""
    parts = tok.split(".")
    for k in range(len(parts), 0, -1):
        t = ".".join(parts[:k])
        nsp = d["ns"].split(".") if d["ns"] else []
        for j in range(len(nsp), -1, -1):
            c = ".".join(nsp[:j] + [t])
            if c in decls:
                return [c]
        hits = []
        for o in d["whole"]:
            for pre in [o] + [".".join(nsp[:j] + [o]) for j in range(len(nsp), 0, -1)]:
                if pre + "." + t in decls:
                    hits.append(pre + "." + t)
        for o, names in d["sel"]:
            if parts[0] in names and o + "." + t in decls:
                hits.append(o + "." + t)
        if hits:
            return sorted(set(hits))
    return []

ambiguous = 0
for full in order:
    d = decls[full]
    body = "\n".join(d["body"])
    d["lit"] = len(re.findall(re.escape(LIT) + r"(?![0-9A-Fa-f_])", body))
    d["param"] = bool(BINDER.search(body)) or d["varbase"]
    deps = set()
    scrub = re.sub(r"\(\s*base\s*:=", "(", body)   # a named argument is not a mention
    for m in TOK.finditer(scrub):
        tok = m.group(0)
        if tok == "base" and d["param"]:
            continue
        r = resolve(tok, d)
        if len(r) > 1:
            ambiguous += 1
        for x in r:
            if x != full:
                deps.add(x)
    d["deps"] = deps
    d["const"] = BASE in deps

def closure(seeds):
    seen, todo = set(), list(seeds)
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x); todo.extend(decls[x]["deps"])
    return seen

memo = {}
def reaches(full, goals):
    key = (full, goals)
    if key not in memo:
        memo[key] = bool(closure([full]) & set(goals))
    return memo[key]

seeds = [f for f in order if decls[f]["mod"].split(".")[-1] in TARGET_FILES and decls[f]["mod"].startswith("Brownfield.S2B.")]
clo = closure(seeds)
for g in [BASE] + [x for v in MARKS.values() for x in v]:
    assert g in decls, "CONTROL: %s is not a declaration this script found" % g
assert decls[BASE]["lit"] == 1, "CONTROL: the base's own definition does not hold the literal"

os.makedirs(OUT, exist_ok=True)
rows = []
for f in order:
    if f not in clo:
        continue
    d = decls[f]
    tags = {k: reaches(f, tuple(v)) or f in v for k, v in MARKS.items()}
    rows.append((d["mod"].split(".")[-1], d["line"], f, d["kind"], d["lit"], int(d["const"]), int(d["param"]),
                 int(tags["chk"]), int(tags["unc"]), int(tags["cnt"]), int(tags["called"])))
with open(os.path.join(OUT, "base_census.tsv"), "w", encoding="utf-8") as fh:
    fh.write("file\tline\tname\tkind\tlit\tconst\tparam\tchk\tunc\tcnt\tcalled\n")
    for r in rows:
        fh.write("\t".join(str(x) for x in r) + "\n")

def cnt(pred):
    return sum(1 for r in rows if pred(r))
print("files read (Brownfield.*): %d; imports outside, not read: %d; declarations found: %d; in the closure of the %d declarations of the six two-pass files: %d"
      % (len(files), len(outside), len(decls), len(seeds), len(rows)))
print("LIMITS: text resolution; ambiguous tokens (all readings taken): %d; `open` lines not handled: %d" % (ambiguous, unhandled_open))
print("in the closure: LIT %d declarations (%d occurrences); CONST %d; PARAM (a binder `base`) %d"
      % (cnt(lambda r: r[4] > 0), sum(r[4] for r in rows), cnt(lambda r: r[5]), cnt(lambda r: r[6])))
for k, col in (("the checked writer's program", 7), ("the unchecked writer's program", 8), ("the count's program", 9), ("`Called`", 10)):
    sel = [r for r in rows if r[col]]
    print("reach %s: %d declarations; of them LIT %d, CONST %d, PARAM %d" % (k, len(sel), sum(1 for r in sel if r[4]), sum(1 for r in sel if r[5]), sum(1 for r in sel if r[6])))
only_chk = [r for r in rows if r[7] and not r[8]]
both = [r for r in rows if r[7] and r[8]]
print("reach the checked writer and NOT the unchecked: %d; reach both: %d" % (len(only_chk), len(both)))
called_noprog = [r for r in rows if r[10] and not (r[7] or r[8] or r[9])]
print("reach `Called` and no program of the three: %d" % len(called_noprog))
print()
print("PER FILE, the declarations that reach the checked writer's program (name:line [L=literal C=constant U=also the unchecked writer K=also the count]):")
perfile = collections.OrderedDict()
for r in rows:
    if r[7]:
        perfile.setdefault(r[0], []).append(r)
for fn, rs in perfile.items():
    print("  %s (%d): %s" % (fn, len(rs), ", ".join("%s:%d%s" % (r[2].split(".")[-1], r[1],
          ("[" + ("L" if r[4] else "") + ("C" if r[5] else "") + ("U" if r[8] else "") + ("K" if r[9] else "") + "]") if (r[4] or r[5] or r[8] or r[9]) else "") for r in rs)))
print()
print("LIT or CONST declarations that reach NO program of the three (name file:line occurrences):")
for r in rows:
    if (r[4] or r[5]) and not (r[7] or r[8] or r[9]):
        print("  %s %s:%d lit=%d const=%d called=%d" % (r[2], r[0], r[1], r[4], r[5], r[10]))
print()
print("PARAM declarations in the closure, per file: " + ", ".join("%s %d" % kv for kv in collections.Counter(r[0] for r in rows if r[6]).most_common()))
