"""row 730 price input: does the hardened mode (poison, movechk) compose with capvar / framecap on the chain mode (layer,
nodefault)? Read-only: imports T from the brownfield tree, translates each object .ll, prints ACC/REJ per mode."""
import glob
import importlib.util
import os
import sys

root = sys.argv[1]
spec = importlib.util.spec_from_file_location('T', os.path.join(root, 'tools', 'llvm2s1.py'))
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)

modes = [
    ('chain', dict(layer=True, nodefault=True)),
    ('chain+hard', dict(layer=True, nodefault=True, poison=True, movechk=True)),
    ('capvar', dict(layer=True, nodefault=True, capvar=True)),
    ('capvar+hard', dict(layer=True, nodefault=True, capvar=True, poison=True, movechk=True)),
    ('framecap', dict(layer=True, nodefault=True, framecap=True)),
    ('framecap+hard', dict(layer=True, nodefault=True, framecap=True, poison=True, movechk=True)),
]
files = sorted(glob.glob(os.path.join(root, 'object*', '*.ll')))
tally = {}
for f in files:
    src = open(f).read()
    row = []
    for name, kw in modes:
        try:
            T.translate(src, **kw)
            o = 'ACC'
        except Exception as e:  # T rejects by raising
            o = 'REJ'
        row.append(o)
    key = ' '.join('%s=%s' % (m[0], o) for m, o in zip(modes, row))
    tally.setdefault(key, []).append(os.path.relpath(f, root))
for k, v in sorted(tally.items(), key=lambda kv: -len(kv[1])):
    print(len(v), k)
    print('   ', ' '.join(v))
print('files=%d' % len(files))
