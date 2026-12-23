"""Write a probe's free-variable size list into a .lean file at a marker line.

usage: gen_sizes2.py LOG LEAN MARKER
Reads LOG's tail after the last 'Build completed successfully'. Takes:
  - the first two bracketed lists (the free list, then the concrete list);
  - the scalar lines 'fun ... => N' in order: the first is the instruction COUNT and the second the SUM.
Every expectation comes from the log itself. It refuses (exit 1) unless the free list is all numerals, has COUNT elements and
sums to SUM, and equals the concrete list, and unless MARKER occurs exactly once in LEAN. It prints what it checked."""
import re
import sys

log, lean, marker = sys.argv[1], sys.argv[2], sys.argv[3]
t = open(log, encoding='utf-8').read()
tail = t[t.rindex('Build completed successfully'):]
lists = re.findall(r'\[([0-9,\s]+)\]', tail)
scalars = [int(x) for x in re.findall(r'^fun [a-z ]+ => ([0-9]+)$', tail, re.M)]
if len(lists) < 2 or len(scalars) < 2:
    sys.exit(f'lists {len(lists)} scalars {len(scalars)}')
free = [int(x) for x in lists[0].replace('\n', ' ').split(',')]
conc = [int(x) for x in lists[1].replace('\n', ' ').split(',')]
count, total = scalars[0], scalars[1]
ok = len(free) == count and sum(free) == total and free == conc
print(f'free len {len(free)} (count {count}) sum {sum(free)} (sum {total}) equal-to-concrete {free == conc} '
      f'values {sorted(set(free))}')
if not ok:
    sys.exit('REFUSED: mismatch')
src = open(lean, encoding='utf-8').read()
if src.count(marker) != 1:
    sys.exit(f'REFUSED: marker count {src.count(marker)}')
chunks = [free[i:i + 30] for i in range(0, len(free), 30)]
body = ',\n'.join('      ' + ', '.join(str(x) for x in c) for c in chunks)
src = src.replace(marker, '    [\n' + body + ']')
open(lean, 'w', encoding='utf-8').write(src)
print('wrote', len(free), 'sizes')
