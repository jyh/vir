#!/usr/bin/env python3
"""STATUS-vir row 1016 (PRICE-STEPS-UNESC, BEFORE any checker or claims line): a census of probes/steps2/UnescPaths.lean's printer
output (logs/bf-1270.log), read from the log, nothing typed. Labels 0..N-1 are the dispatcher's; a label whose block is
byte-equal to the last real label's is the dispatcher's default arm and is dropped (labels 19..79 repeat label 18 here).
Prints: the labels and their paths; the call graph and its strongly connected classes; every load and store by its capability's
words; the let-blocks and FAULT leaves; the tests by form; how each word changes on each edge; and, for the measure d =
toNat (len - idx) of the from capability (words 6 and 11, read off the loads below, not assumed), every elementary cycle with
its price and its decrements of idx, so the rate a claim a + rd * d needs is the largest price per decrement.
Usage: unesc_census.py logs/bf-1270.log"""
import re, sys
from collections import defaultdict, Counter

txt = open(sys.argv[1], encoding='utf-8').read()
start = txt.index('table length nt=')
body = txt[start:txt.index('\nsaltbuild COUNTS')]
blocks = re.split(r'^LABEL (\d+)\n', body, flags=re.M)
main = blocks[0].strip()
labels = {int(blocks[i]): blocks[i + 1] for i in range(1, len(blocks), 2)}
last = max(labels)
# drop the default-arm repeats: the trailing run of labels equal to the final one
k = last
while k - 1 in labels and labels[k - 1] == labels[last]:
    k -= 1
real = {l: b for l, b in labels.items() if l <= k}
print('MAIN:', main[:200])
print(f'labels printed {len(labels)}; real (the default arm repeats from {k + 1} dropped) {len(real)}: 0..{k}')
PATH = re.compile(r'^  (CALL f=0 to (\d+)|RET|FAULT) price (\d+) \| (.*)$', re.M)
WORDS = re.compile(r'^      words\(\d+\) (.*)$', re.M)
edges, paths = defaultdict(list), []
loads, stores, lets, faults, tests = Counter(), Counter(), 0, 0, Counter()
for l, b in sorted(real.items()):
    ps = PATH.findall(b)
    ws = WORDS.findall(b)
    wi = 0
    for kind, tgt, price, trail in ps:
        kind = kind.split()[0]
        words = None
        if kind == 'CALL':
            words = dict(x.split(':', 1) for x in ws[wi].split()); wi += 1
            edges[l].append((int(tgt), int(price), words, trail))
        paths.append((l, kind, int(tgt) if tgt else None, int(price), trail))
        for m in re.finditer(r'\{LOAD c\d+ idx=(\S+) base=(\S+) len=(\S+)\}', trail):
            loads[(m.group(2), m.group(3))] += 1
        for m in re.finditer(r'\{STORE c\d+ idx=(\S+) base=(\S+) len=(\S+)\}', trail):
            stores[(m.group(2), m.group(3))] += 1
        lets += trail.count('LET{')
        faults += kind == 'FAULT'
        for m in re.finditer(r'(?:NOT )?\[([^\]]*(?:\][^\]@]*)*)\]@', trail):
            t = m.group(1)
            form = ('idx test' if re.search(r'w6\S*\s*==', t) or re.search(r'w5\S*\s*==', t) else
                    'x test (w4)' if 'w4 ' in t else
                    'byte test (a loaded cell)' if '<M0[' in t else
                    'room test (w3 - w5)' if 'w3' in t else
                    'flag test (w12)' if 'w12' in t else 'other')
            tests[form] += 1
print(f'paths {len(paths)}: by kind {dict(Counter(p[1] for p in paths))}; let-blocks on paths {lets}; FAULT leaves {faults}')
print('loads by capability (base, len):', dict(loads))
print('stores by capability (base, len):', dict(stores))
print('tests by form (each printed test on a path, both arms counted):', dict(tests))
# word changes on edges
chg = defaultdict(Counter)
for l, es in edges.items():
    for t, p, w, tr in es:
        for i, v in w.items():
            if i == '0':
                continue
            if v != f'w{i}':
                chg[i][f'{l}->{t}: {v}'] += 1
for i in sorted(chg, key=int):
    print(f'word {i} changes on:', ', '.join(sorted(chg[i])))
# strongly connected classes (Tarjan)
idx, low, on, st, comps, n = {}, {}, set(), [], [], [0]
def sc(v):
    idx[v] = low[v] = n[0]; n[0] += 1; st.append(v); on.add(v)
    for t, *_ in edges.get(v, ()):
        if t not in idx:
            sc(t); low[v] = min(low[v], low[t])
        elif t in on:
            low[v] = min(low[v], idx[t])
    if low[v] == idx[v]:
        c = []
        while True:
            x = st.pop(); on.discard(x); c.append(x)
            if x == v:
                break
        comps.append(sorted(c))
for v in sorted(real):
    if v not in idx:
        sc(v)
print('strongly connected classes (size > 1):', [c for c in comps if len(c) > 1])
# elementary cycles with price and decrements of word 6 (from's index): an edge's decrement is read from its words:
# 'w6+c*' or 'w6+c' is c, 'w6' is 0
def dec6(w):
    v = w.get('6', 'w6')
    m = re.fullmatch(r'w6(?:\+(\d+))?\*?', v)
    return int(m.group(1) or 0) if m else None
cyc = []
def dfs(s, v, seen, pr, de, path):
    for t, p, w, tr in edges.get(v, ()):
        d = dec6(w)
        if d is None:
            continue
        if t == s:
            cyc.append((pr + p, de + d, path + [t]))
        elif t > s and t not in seen:
            dfs(s, t, seen | {t}, pr + p, de + d, path + [t])
for s in sorted(real):
    dfs(s, s, {s}, 0, 0, [s])
print(f'elementary cycles {len(cyc)} (an edge whose word 6 is not w6 plus a constant is not followed)')
for pr, de, pa in sorted(cyc, key=lambda c: -(c[0] / max(c[1], 1e-9)))[:12]:
    print(f'  price {pr:6d} decrements {de}  per decrement {pr / de if de else float("inf"):9.1f}  {"->".join(map(str, pa))}')
zero = [c for c in cyc if c[1] == 0]
print('cycles that do NOT advance word 6:', len(zero), [c[2] for c in zero][:5])
