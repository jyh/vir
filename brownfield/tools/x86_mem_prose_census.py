"""x86_mem_prose_census.py — STATUS-vir row 798's copy census: sentences in brownfield/*.md (tracked) that mention x86 AND an output-memory word, flattened so a
hard-wrapped sentence matches. Prints file, a sentence index and the sentence (trimmed). Control: a planted sentence is found.
usage: python3 -I tools/x86_mem_prose_census.py BROWNFIELD_DIR"""
import os
import re
import subprocess
import sys

BF = sys.argv[1]
# The population's own failure is refused (2026-12-08, row 944, evidence's O111 rank 5 NOTE 5): outside a git checkout
# `git ls-files` failed unchecked and the run printed "files scanned: 0 … hits: 0" with rc 0; the in-memory control saw nothing.
ls = subprocess.run(['git', '-C', BF, 'ls-files', '*.md'], capture_output=True, text=True)
files = ls.stdout.split()
if ls.returncode != 0 or not files:
    print('x86_mem_prose_census: REFUSED: git ls-files rc %d, %d files (BROWNFIELD_DIR must be a git checkout)'
          % (ls.returncode, len(files)))
    sys.exit(2)
MEM = re.compile(r'(output buffer|the buffer|its output|\bdst\b|q0 holding|holds the|\bwrites\b|\bcopies\b|the heap|\*bufp|\*buflenp|out-cell|output memory|its memory)', re.I)
X86 = re.compile(r'x86', re.I)


def sentences(text):
    flat = ' '.join(text.split())
    return re.split(r'(?<=[.;])\s+(?=[A-Z`*(|-])', flat)


def scan(name, text):
    out = []
    for i, s in enumerate(sentences(text)):
        if X86.search(s) and MEM.search(s):
            out.append((name, i, s[:300]))
    return out


ctl = scan('CONTROL', 'Nothing here. The x86 theorem says the output buffer holds enc s. Done.')
assert len(ctl) == 1, ctl
hits = []
for f in files:
    hits += scan(f, open(os.path.join(BF, f), encoding='utf-8', errors='replace').read())
print('files scanned: %d; control found: %d; hits: %d' % (len(files), len(ctl), len(hits)))
for f, i, s in hits:
    print('%s #%d: %s' % (f, i, s))
