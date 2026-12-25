#!/usr/bin/env python3
"""Census of int `.prim .add` atoms in T's crc32 cap-var term: classify each add by its operands.

Reads the term file given as argv[1]; prints counts derived from the bytes (never typed).
"""
import re
import sys

src = open(sys.argv[1], encoding="utf-8").read()
TAG = ".prim .add ["
n_total = src.count(TAG)


def args_of(s, i):
    """Return the text of the bracketed argument list that starts at s[i] == '['."""
    depth = 0
    for j in range(i, len(s)):
        c = s[j]
        if c in "[(":
            depth += 1
        elif c in "])":
            depth -= 1
            if depth == 0:
                return s[i + 1 : j]
    raise ValueError("unbalanced")


classes = {}
chain_lens = []
pos = 0
outer_seen = set()
while True:
    k = src.find(TAG, pos)
    if k < 0:
        break
    body = args_of(src, k + len(TAG) - 1)
    if body.startswith("(.const (.int 0)), (.var "):
        cls = "zero_plus_var (table index)"
    elif body.startswith("(.prim .add ["):
        cls = "add_of_add (inner chain link)"
    elif re.match(r"^\(\.fst \(\.snd ", body) and body.rstrip().endswith("(.const (.int 1))"):
        cls = "field_plus_1 (chain base)"
    else:
        cls = "other: " + body[:60]
    classes[cls] = classes.get(cls, 0) + 1
    pos = k + 1

# chain atoms: an add NOT nested inside another add's argument list; its depth = number of adds inside it
pos = 0
spans = []
while True:
    k = src.find(TAG, pos)
    if k < 0:
        break
    body = args_of(src, k + len(TAG) - 1)
    spans.append((k, k + len(TAG) + len(body)))
    pos = k + 1
outer = [s for s in spans if not any(o[0] < s[0] and s[1] <= o[1] for o in spans)]
for (a, b) in outer:
    chain_lens.append(src[a:b + 1].count(TAG))

print("adds_total", n_total)
for c in sorted(classes):
    print("class", classes[c], c)
print("outermost_add_atoms", len(outer))
print("adds_per_outermost_atom", sorted(chain_lens))
print("sum_check", sum(chain_lens))
