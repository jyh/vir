"""Count each object's call targets (llvm.dbg.* excluded) in its .O0.ll: the library and helper surface T would meet."""
import collections
import re
import sys

for p in sys.argv[1:]:
    c = collections.Counter(m for m in re.findall(r'\bcall [^@\n]*@([A-Za-z_][\w.]*)', open(p, encoding='utf-8').read())
                            if not m.startswith('llvm.dbg'))
    print(f'{p.rsplit("/", 1)[-1]:44s} {sum(c.values()):3d} calls: ' + ', '.join(f'{k}x{v}' for k, v in sorted(c.items())))
