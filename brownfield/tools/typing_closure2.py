"""Typing-dependent theorems in the B chain, transitively. A theorem is DIRECT if its text (statement or proof, up to the next
top-level declaration) names HasTypeB / inferTB / an InferB. lemma; it is DEPENDENT if its text names (as a whole word) a direct or
dependent theorem of the chain. Prints per file: theorems, direct, transitive, and their bytes; and the definitions copied."""
import re
import sys

files = ["Sim2B", "S2B", "NoOvfB", "ComposeB", "NoOvfSrcB", "InferB"]
decl = re.compile(r"^(?:private |noncomputable )*(theorem|lemma|def|structure|inductive|abbrev|instance)\s+(\S+)", re.M)
blocks = []          # (file, kind, name, text)
for f in files:
    s = open(sys.argv[1] + "/" + f + ".lean", encoding="utf-8").read()
    ms = list(decl.finditer(s))
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(s)
        blocks.append((f, m.group(1), m.group(2), s[m.start():end]))
thms = [b for b in blocks if b[1] in ("theorem", "lemma")]
dep = {b[2] for b in thms if re.search(r"HasTypeB|inferTB|InferB\.|\bBodyOK\b|\bCodeRel\b|\bSRel\b", b[3])}
changed = True
while changed:
    changed = False
    for f, k, n, t in thms:
        if n in dep:
            continue
        body = t.split(":=", 1)[1] if ":=" in t else t
        for d in list(dep):
            short = d.split(".")[-1]
            if re.search(r"(?<![\w.])" + re.escape(d) + r"(?![\w'])", t) or re.search(r"(?<![\w'])" + re.escape(short) + r"(?![\w'])", body):
                dep.add(n)
                changed = True
                break
tot_t = tot_d = 0
for f in files:
    ts = [b for b in thms if b[0] == f]
    ds = [b for b in ts if b[2] in dep]
    defs = [b for b in blocks if b[0] == f and b[1] not in ("theorem", "lemma")]
    tot_t += len(ts)
    tot_d += len(ds)
    print(f"{f:10s} theorems={len(ts):3d} typing-dependent={len(ds):3d} ({sum(len(b[3].encode()) for b in ds)} B)  defs-copied={len(defs)}")
    for b in ds:
        print("    ", b[2])
print("TOTAL theorems", tot_t, "typing-dependent", tot_d)
