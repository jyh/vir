"""Which S3 modules in S3.Proved's closure import (transitively) one of the B-duplicated originals (VIRC.S2, Sim2, Compose, Infer,
NoOvf, NoOvfSrc)? Those would need B copies (re-pointed imports) for an x86 edge over the B chain; the rest are reusable as is.
Prints each such module with its byte size and its DIRECT imports among the originals. Reads import lines only."""
import os
import re
import sys

roots = ["s3", "compiler", "l2", "l1", "bridge"]
orig = {"VIRC.S2", "VIRC.Sim2", "VIRC.Compose", "VIRC.Infer", "VIRC.NoOvf", "VIRC.NoOvfSrc"}


def path_of(mod):
    rel = mod.replace(".", "/") + ".lean"
    for r in roots:
        p = os.path.join(r, rel)
        if os.path.exists(p):
            return p
    return None


imports = {}


def imps(mod):
    if mod in imports:
        return imports[mod]
    p = path_of(mod)
    if p is None:
        imports[mod] = None
        return None
    out = []
    for line in open(p, encoding="utf-8"):
        m = re.match(r"^import\s+(\S+)", line)
        if m:
            out.append(m.group(1))
    imports[mod] = out
    return out


closure = {}


def clo(mod, seen=None):
    if mod in closure:
        return closure[mod]
    res = set()
    for i in imps(mod) or []:
        if path_of(i) is None:
            continue
        res.add(i)
        res |= clo(i)
    closure[mod] = res
    return res


top = sys.argv[1] if len(sys.argv) > 1 else "S3.Proved"
allm = {top} | clo(top)
above = sorted(m for m in allm if m.startswith("S3.") and (clo(m) | {m}) & orig and m not in orig)
tot = 0
for m in above:
    sz = os.path.getsize(path_of(m))
    tot += sz
    direct = sorted(set(imps(m) or []) & orig)
    print(f"{m:24s} {sz:7d} B  direct-orig={','.join(direct) or '-'}")
print(f"S3 modules above the originals: {len(above)}, {tot} B; S3 modules in the closure: {sum(1 for m in allm if m.startswith('S3.'))}")
