#!/usr/bin/env python3
"""STATUS-vir row 1024, route step 3: the claims table for StepsCheckZK (items 1 to 3 in) on c-ares's hardened count, and the
controls' predicted lists, from cares_z_walk.py's walk and design (imported by path, nothing copied): its parser on logs/bf-1280.log,
its derived loop, tail and z lows, its least rz and least a, all three switches on (they are now the checker's rules). In Lean a
claim is NSZK.EntZ: px, pi, pl, pb, pdb, pdl, zi, zx, a, rx, rz, box (x lo, x hi, z lo, z hi). No dst: pdb = pdl = 9, past the six
words (item 3's form). D-ZERO at label 0 (no index word: zi true, pi 0). zx: 2^64 where ZP is assumed (every x), -1 never.
The controls, each a change the checker has a lever for (a table edit or a ParZ switch), each list from the model's `failing`:
  CZ1 rz 2011 -> 2010 at every label with rz;  CZ2 Z-TEST off (ParZ.ztest false);  CZ3 Z-KNOWN off (ParZ.zknown false);
  CZ4 label 4's z low 3 -> 2;  CZ5 label 0's a one less;  CZ6 label 3's z low 2 -> 1.
Usage (from brownfield/): python3 -I -B probes/steps2/cares_zk_claims.py logs/bf-1280.log"""
import importlib.util, os, sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('cares_z_walk', os.path.join(here, 'cares_z_walk.py'))
W = importlib.util.module_from_spec(spec)
sys.path.insert(0, here)
spec.loader.exec_module(W)

main_, labels = W.parse(sys.argv[1])
last = max(p['to'] for k in labels for p in labels[k] if p['kind'] == 'call')
labels = {k: v for k, v in labels.items() if k <= last}
D0, loop = W.design_for(labels, 0, {})
zl = W.zlows(labels, D0)
lo, hi = 0, 20000
while lo < hi:
    mid = (lo + hi) // 2
    if W.least_a(labels, W.design_for(labels, mid, zl)[0], W.RULES) is None:
        lo = mid + 1
    else:
        hi = mid
rz = lo
D = W.design_for(labels, rz, zl)[0]
a = W.least_a(labels, D, W.RULES)
assert not W.failing(labels, D, a, W.RULES)
A = main_['price'] + a[0] + rz
print(f'cares_zk_claims.py on {os.path.basename(sys.argv[1])}: rz {rz}, a {a}')
print(f'BOUND word program {main_["price"]} + {a[0]} + {rz} (z + 1) = {A} + {rz} z; machine (+3, as rows 1012 and 1020): {A + 3} + {rz} z')


def mod(D0, ks, **kv):
    D1 = {k: dict(v) for k, v in D0.items()}
    for k in ks:
        D1[k].update(kv)
    return D1


withz = [k for k in D if D[k]['rz'] == rz]
a5 = dict(a); a5[0] = a[0] - 1
ctl = [
    ('CZ1', f'rz {rz} -> {rz - 1} at labels {withz}', W.failing(labels, mod(D, withz, rz=rz - 1), a, W.RULES)),
    ('CZ2', 'Z-TEST off', W.failing(labels, D, a, dict(W.RULES, ztest=False))),
    ('CZ3', 'Z-KNOWN off', W.failing(labels, D, a, dict(W.RULES, zknown=False))),
    ('CZ4', "label 4's z low 3 -> 2", W.failing(labels, mod(D, [4], bz=(2, W.M64)), a, W.RULES)),
    ('CZ5', "label 0's a one less", W.failing(labels, D, a5, W.RULES)),
    ('CZ6', "label 3's z low 2 -> 1", W.failing(labels, mod(D, [3], bz=(1, W.M64)), a, W.RULES)),
]
for cid, what, f in ctl:
    print(f'{cid} {what}: refuses {sorted(f)}')
print('claims table for Lean (label: px, pi, pl, pb, pdb, pdl, zi, zx, a, rx, rz, x lo, x hi, z lo, z hi):')
for k in sorted(D):
    e = D[k]
    zx = '2 ^ 64' if e['zx'] == W.ZBIG else str(e['zx'])
    print(f'  {k}: {e["px"]}, {0 if e["pi"] is None else e["pi"]}, {e["pl"]}, {e["pb"]}, 9, 9, '
          f'{"true" if e["pi"] is None else "false"}, {zx}, {a[k]}, {e["rx"]}, {e["rz"]}, 0, 2 ^ 64, {e["bz"][0]}, 2 ^ 64')
