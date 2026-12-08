"""Row 681: close the L1-L5 list's OPEN rows by chain-closure rows. Iterate: measure with headline_apps at SHA; for every OPEN row,
each library encloser the list does not name (not '' / '<example>' / '<probe>...') is resolved to its unique library
`theorem|lemma` declaration in the layer dirs and appended as a row (source e: chain closure; layer and search inherited from the
layer dir, read from the existing list). Stops when a pass adds nothing. Prints each added row and each unresolved encloser
(no theorem/lemma declaration: a def, an instance, a structure field, or a name declared more than once).
usage: python3 -I chain_close.py <vir root> <sha> <list in> <list out>"""
import importlib.util
import re
import sys

root, sha, lin, lout = sys.argv[1:5]
spec = importlib.util.spec_from_file_location('ha', f'{root}/harness/headline_apps.py')
ha = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ha)
lines = open(lin, encoding='utf-8').read().rstrip('\n').split('\n')
rows = ha.read_list(lin)
LAY = {}
for layer, name, dpath, dline, search in rows:
    LAY[dpath.split('/', 1)[0]] = (layer, ' '.join(search))
files = [f for f in ha.git(root, 'ls-tree', '-r', '--name-only', sha).splitlines()
         if f.endswith('.lean') and f.split('/', 1)[0] in LAY and '/.lake/' not in f]
lib = [f for f in files if ha.kind(f) == 'lib' and not f.split('/')[-1].startswith('Audit')]
blobs = {f: ha.git(root, 'show', f'{sha}:{f}') for f in lib}


def resolve(name):
    pat = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+(?:[\w.]*\.)?'
                     + re.escape(name) + r'(?!' + ha.IDC + r')')
    hits = [(f, k) for f in lib for k, ln in enumerate(blobs[f].split('\n'), start=1) if pat.match(ln)]
    return hits


added, unresolved = [], {}
for it in range(1, 20):
    rows = ha.read_list(lout if it > 1 else lin)
    res = ha.measure(root, sha, rows)
    gr = ha.ground(rows, res)
    names = {n for _, n, *_ in rows}
    new = []
    for l, n, *_ in rows:
        if gr[(l, n)] != 'OPEN':
            continue
        for e in sorted(res[(l, n)]['by']):
            if e in names or e in ('', '<example>') or e.startswith('<probe>') or e in unresolved or e in [x[1] for x in new]:
                continue
            h = resolve(e)
            if len(h) != 1:
                unresolved[e] = f'{len(h)} theorem/lemma declarations (applies {l}.{n})'
                continue
            f, k = h[0]
            layer, search = LAY[f.split('/', 1)[0]]
            new.append((layer, e, f'{f}:{k}', search, 'e'))
    open_n = sum(v == 'OPEN' for v in gr.values())
    print(f'pass {it}: rows {len(rows)}, OPEN {open_n}, UNGROUNDED {sum(v == "UNGROUNDED" for v in gr.values())}, adding {len(new)}')
    if not new:
        break
    added += new
    lines += ['\t'.join(r) for r in new]
    with open(lout, 'w', encoding='utf-8') as fo:
        fo.write('\n'.join(lines) + '\n')
print('ADDED', len(added))
for r in added:
    print('  ' + '\t'.join(r))
print('UNRESOLVED', len(unresolved))
for e, why in unresolved.items():
    print(f'  {e}: {why}')
for l, n, *_ in rows:
    if gr[(l, n)] != 'GROUNDED':
        print(f'FINAL {gr[(l, n)]} {l}.{n} by {sorted(res[(l, n)]["by"])}')
