#!/usr/bin/env python3
"""Transitive import closure of Lean modules over a set of source roots (no mathlib/Lean core: those are skipped).

usage: import_closure.py ROOT1,ROOT2,... MODULE [MODULE...] [--want MOD1,MOD2,...]
Prints, for each requested MODULE, which of the --want modules are in its closure, and the closure size.
"""
import os
import re
import sys

roots = sys.argv[1].split(",")
args = sys.argv[2:]
want = []
if "--want" in args:
    i = args.index("--want")
    want = args[i + 1].split(",")
    args = args[:i] + args[i + 2:]


def path_of(mod):
    rel = mod.replace(".", "/") + ".lean"
    for r in roots:
        p = os.path.join(r, rel)
        if os.path.isfile(p):
            return p
    return None


IMP = re.compile(r"^import\s+(\S+)", re.M)
cache = {}


def imports(mod):
    if mod in cache:
        return cache[mod]
    p = path_of(mod)
    if p is None:
        cache[mod] = None
        return None
    with open(p, encoding="utf-8") as f:
        src = f.read()
    cache[mod] = IMP.findall(src)
    return cache[mod]


def closure(mod):
    seen = set()
    stack = [mod]
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        ims = imports(m)
        if ims:
            stack.extend(ims)
    return seen


for m in args:
    c = closure(m)
    local = sorted(x for x in c if path_of(x))
    print(f"{m}: closure_local={len(local)}")
    for w in want:
        print(f"  {w}: {'IN' if w in c else 'out'}")
