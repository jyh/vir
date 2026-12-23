"""unesc_w_labels.py (row 820, PRICE-UNESC-W-0B §1): T's block labels of the D6 packed fixed term vs sudo's fixed W twin (the
hardened intake), digits stripped; the best label offset. usage (from brownfield/): python3 -I tools/unesc_w_labels.py BROWNFIELD_DIR"""
import importlib.util, os, re, sys
BF = sys.argv[1]
spec = importlib.util.spec_from_file_location('T', os.path.join(BF, 'tools', 'llvm2s1.py'))
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
H = dict(layer=True, nodefault=True, capvar=True, movechk=True, poison_join=True)
d6 = T.translate(open(os.path.join(BF, 'object-SUDO/unescape_packed_fixed.O0.ll')).read(), **H)[1]
w = T.translate(open(os.path.join(BF, 'object-SUDO/unescape_fixed_w.O0.ll')).read(), heapcap=True, outtag=True, gepchain=True,
                intag=2, retheap=True, **H)[1]
strip = lambda l: re.sub(r'\d+$', '', l)
print('D6 packed fixed: %d blocks' % len(d6['labels']))
print('  ', ' '.join('%d:%s' % (i, l) for i, l in enumerate(d6['labels'])))
print('W fixed: %d blocks' % len(w['labels']))
print('  ', ' '.join('%d:%s' % (i, l) for i, l in enumerate(w['labels'])))
ds = [strip(l) for l in d6['labels']]
ws = [strip(l) for l in w['labels']]
best = None
for off in range(len(ws)):
    run = 0
    for i in range(len(ds)):
        if off + i < len(ws) and ws[off + i] == ds[i]:
            run += 1
    if best is None or run > best[1]:
        best = (off, run)
print('best offset %d: %d of %d D6 labels match (digits stripped)' % (best[0], best[1], len(ds)))
off = best[0]
for i, l in enumerate(d6['labels']):
    j = off + i
    print('  D6 b%-2d %-18s W b%-2s %-18s %s' % (i, l, j, w['labels'][j] if j < len(w['labels']) else '-',
          'SAME' if j < len(ws) and ws[j] == ds[i] else 'DIFF'))
print('D6 layout', [n for _, n in d6['layout']])
print('W  layout', [n for _, n in w['layout']])
