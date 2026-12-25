#!/usr/bin/env python3
"""STATUS-vir row 1032, first act: a MODEL run of cares_z_walk.py's walk (StepsCheckZK's rules as row 1024's model reads them;
imported by path, nothing copied) over the printer log of sudo's fixed unescape loop (logs/bf-1270.log, UnescPaths.lean, the log
unesc_claims.py reads), with a design for unescape, to test the question the row puts first: can ANY StepsCheckZK table close the
loop's edge 16 -> 1 (word 4 less 1, word 6 plus 1), the step past each NUL of the k packed strings? No Lean is run; nothing here is a
claim about the Lean checker beyond the model's reading of it.

Two changes to the walk's input, both stated: (1) the printer writes label 18's test as a bare word (`w12@935`), which
cares_z_walk.items_of asserts on; such a token is read here as an item of kind 'bare', which the walk skips (its mid-path price
check at @935 included: a model difference, on the tail only; no price is checked in (A) to (C): a is 10**9 everywhere). (2) the design:
x is word 4 (label 0: word 2, the k MAIN passes), the index word 6 (label 0: none, D-ZERO), from's base 10 and length 11, the dst
(user_args) base 8 and length 9, as unesc_census.out's MAIN words and loads/stores by capability read; rx 0; full x box; ZP assumed
(zx = every x) on the loop's labels and label 0, never (zx = -1, rz 0) on the tail; the item-3 switch `nodst` OFF (the count has a
dst: Z-STORE and Z-CALL (i)'s dst words are checked).
What it prints: (A) the design with cares_z_walk's own z-low derivation (adapted to word 6), the least rz with a fixpoint searched to
10**6, and every refused path at rz 10**6 with a = 10**9 everywhere (so only structural refusals show, no price); (B) the same with
label 3's z low forced to L = 0..6 and propagated; (C) the design where label 1 never assumes ZP (zx -1 on labels 1, 2, 3 and the
labels they reach), the other arm of Z-CALL at 16 -> 1.
usage (from brownfield/): python3 -I -B probes/steps2/unesc_zk_walk.py logs/bf-1270.log"""
import importlib.util, os, re, sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('cares_z_walk', os.path.join(here, 'cares_z_walk.py'))
W = importlib.util.module_from_spec(spec)
sys.path.insert(0, here)
spec.loader.exec_module(W)
S = W.S
M64, FULL, ZBIG = W.M64, W.FULL, W.ZBIG

_items_of = W.items_of


def items_of(s):
    toks = [t.strip() for t in s.strip().split(' ; ')] if s.strip() else []
    out = []
    for t in toks:
        m = re.fullmatch(r'(NOT )?(w\d+)@(\d+)', t)
        if m:
            out.append(dict(kind='bare', neg=bool(m.group(1)), text=m.group(2), at=int(m.group(3))))
        else:
            out.extend(_items_of(t))
    return out


W.items_of = items_of
RULES = dict(W.RULES, nodst=False)
PX, PI, PL, PB, PDB, PDL = 4, 6, 11, 10, 8, 9
# x boxes: label 1 and the tail take x from 0 (label 1 tests x = 0 and leaves to 17); labels 2..16 are entered past that test, x >= 1;
# XK is any top (k at most XK); label 0's x is k itself
XK = 2 ** 32
XBOX = {0: (0, XK), 1: (0, XK), 11: (0, XK), 14: (0, XK), 17: (0, XK), 18: (0, XK)}

main_, labels = W.parse(sys.argv[1])
last = max(p['to'] for k in labels for p in labels[k] if p['kind'] == 'call')
dropped = sorted(k for k in labels if k > last)
labels = {k: v for k, v in labels.items() if k <= last}
G = W.graph(labels)
loop = sorted(k for k in labels if k in W.reach(G, k))
tail = sorted(k for k in labels if k != 0 and k not in loop)
print(f'unesc_zk_walk.py on {os.path.basename(sys.argv[1])}: labels 0..{last} ({len(dropped)} later labels dropped), '
      f'paths {sum(len(v) for v in labels.values())}; loop {loop}; tail {tail}')
print(f'MAIN words: x (label 0) w2={main_["words"].get(2)}, dst base/len {main_["words"].get(PDB)}/{main_["words"].get(PDL)}, '
      f'src base/len {main_["words"].get(PB)}/{main_["words"].get(PL)}')
e16 = [(j, p['words'].get(PX), p['words'].get(PI)) for j, p in enumerate(labels[16]) if p['kind'] == 'call' and p['to'] == 1]
print(f'edge 16 -> 1 (path, word {PX}, word {PI}): {e16}')


def design(rz, low, nozp=()):
    D = {}
    for k in labels:
        D[k] = dict(px=PX, pi=PI, pl=PL, pb=PB, pdb=PDB, pdl=PDL, zx=ZBIG, rx=0, rz=rz, bx=XBOX.get(k, (1, XK)),
                    bz=(low.get(k, 0), M64))
        if (k != 0 and k not in loop) or k in nozp:
            D[k] = dict(D[k], zx=-1, rz=0 if k not in loop else rz)
    D[0] = dict(D[0], pi=None, px=2)
    return D


def zlows(D, forced, skip=()):
    """cares_z_walk.zlows with the index word 6, some lows forced (never lowered), and some edges (k, to) left out"""
    low = {k: forced.get(k, 0) for k in labels}
    for _ in range(60):
        ch = False
        for k in labels:
            if D[k]['zx'] != ZBIG or k == 0:
                continue
            for p in labels[k]:
                if p['kind'] != 'call' or D[p['to']]['zx'] != ZBIG or (k, p['to']) in skip:
                    continue
                ci = S.idx_off(p['words'].get(PI), D[k]['pi'])
                if ci is None:
                    continue
                n = max(ci + 1 if ci >= 1 else 0, low[p['to']] + ci)
                tested = any(it['kind'] == 'test' and W.Z.z_test(it['text']) and (not it['neg']) != W.Z.z_test(it['text'])[1]
                             for it in p['items'])
                if tested:
                    continue
                if n > low[k]:
                    low[k] = n; ch = True
        if not ch:
            return low
    return None   # no fixpoint: the lows climb without end


BIG = {k: 10 ** 9 for k in labels}


def climb(D, rounds=4):
    """the derivation's lows after each of its first rounds: which labels climb"""
    low = {k: 0 for k in labels}
    for r in range(rounds):
        for k in labels:
            if D[k]['zx'] != ZBIG or k == 0:
                continue
            for p in labels[k]:
                if p['kind'] != 'call' or D[p['to']]['zx'] != ZBIG:
                    continue
                ci = S.idx_off(p['words'].get(PI), D[k]['pi'])
                if ci is None:
                    continue
                tested = any(it['kind'] == 'test' and W.Z.z_test(it['text']) and (not it['neg']) != W.Z.z_test(it['text'])[1]
                             for it in p['items'])
                if not tested:
                    low[k] = max(low[k], ci + 1 if ci >= 1 else 0, low[p['to']] + ci)
        print(f'(A) derivation round {r + 1}: lows {{label: low}} {dict((k, low[k]) for k in loop)}')


def refusals(D):
    f = W.failing(labels, D, BIG, RULES)
    return {k: [x for x in v if 'asks a >=' not in x] for k, v in f.items() if any('asks a >=' not in x for x in v)}


def show(tag, D):
    r = refusals(D)
    print(f'{tag}: z lows {[D[k]["bz"][0] for k in sorted(D)]}; refused paths at {sorted(r)}')
    for k in sorted(r):
        for x in r[k]:
            print(f'    {k} {x}')
    return r


# (A)
D0 = design(0, {})
zl = zlows(D0, {})
print(f'(A) derived z lows: {"NO FIXPOINT (they climb)" if zl is None else zl}')
climb(D0)
zlA = zl if zl is not None else {}
# where the climb is: one round of the derivation's inequalities, printed per call that asks for more than the caller has
for k in loop:
    for p in labels[k]:
        if p['kind'] == 'call' and p['to'] in loop:
            ci = S.idx_off(p['words'].get(PI), PI)
            if ci:
                print(f'(A) call {k} -> {p["to"]}: index +{ci}: Z-CALL (i) asks z low at {k} >= {ci + 1} and >= z low at {p["to"]} + {ci}')
okA = [rz for rz in (1000, 19187, 50000, 10 ** 6) if W.least_a(labels, design(rz, zlA), RULES) is not None]
print(f'(A) rz with a fixpoint among 1000, 19187, 50000, 10**6: {okA}')
rA = show('(A) rz 10**6', design(10 ** 6, zlA))

# (B)
summary = []
for L in range(0, 7):
    zlB = zlows(D0, {1: L}, skip=((16, 1),))
    r = show(f'(B) the derivation without the edge 16 -> 1, label 1 z low forced {L}', design(10 ** 6, zlB))
    summary.append((L, sorted(r)))
print(f'(B) summary (L, refused labels): {summary}')

# (D) label 16's z low raised to what 16 -> 1 asks (max(2, L + 1)), propagated backwards (the edge 16 -> 1 itself left out)
summaryD = []
for L in range(0, 7):
    zlD = zlows(D0, {1: L, 16: max(2, L + 1)}, skip=((16, 1),))
    r = show(f'(D) label 1 z low {L}, label 16 z low {max(2, L + 1)}, propagated', design(10 ** 6, zlD))
    summaryD.append((L, zlD[1], zlD[16], sorted(r)))
print(f'(D) summary (L, z low at 1 after propagation, z low at 16, refused labels): {summaryD}')

# (C)
nz = sorted({1} | W.reach(G, 1))
nz = [k for k in nz if k in loop]
rC = show(f'(C) zx -1 on {nz}', design(10 ** 6, {}, nozp=nz))
okC = W.least_a(labels, design(10 ** 6, {}, nozp=nz), RULES)
print(f'(C) a fixpoint at rz 10**6 with prices: {okC is not None}')
if okC is None:
    # price-only view: which labels' a climbs without end (iterate a fixed number of rounds and read the growth)
    a = {k: 0 for k in labels}
    Dc = design(10 ** 6, {}, nozp=nz)
    for it in range(60):
        for k in labels:
            for p in labels[k]:
                try:
                    req = W.path_req(k, p, Dc, a, RULES)
                except W.Refuse:
                    req = None
                if req is not None and req > a[k]:
                    a[k] = req
        if it == 29:
            a30 = dict(a)
    grow = sorted(k for k in labels if a[k] > a30[k])
    print(f'(C) labels whose least a still grows between rounds 30 and 60: {grow}')
