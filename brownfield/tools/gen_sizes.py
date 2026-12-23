"""Write L94 (the per-instruction sizes at a free a, as bf-071 printed them) into X86Concrete.lean at the marker line.

Reads the committed log; takes the FIRST list after the 'fun a =>' that follows 'Build completed successfully'; checks it has
94 elements summing to 1274 and equals the a = 5 list printed next; replaces the line `  SIZES_PLACEHOLDER` in the .lean file.
Refuses (exit 1) on any mismatch or if the marker is not found exactly once."""
import re
import sys

log, lean = sys.argv[1], sys.argv[2]
t = open(log, encoding='utf-8').read()
tail = t[t.rindex('Build completed successfully'):]
lists = re.findall(r'\[([0-9,\s]+)\]', tail)
if len(lists) < 2:
    sys.exit('fewer than 2 lists in the log tail')
free = [int(x) for x in lists[0].replace('\n', ' ').split(',')]
five = [int(x) for x in lists[1].replace('\n', ' ').split(',')]
if not (len(free) == 94 and sum(free) == 1274 and free == five):
    sys.exit(f'mismatch: len {len(free)} sum {sum(free)} equal {free == five}')
src = open(lean, encoding='utf-8').read()
marker = '  SIZES_PLACEHOLDER'
if src.count(marker) != 1:
    sys.exit(f'marker count {src.count(marker)}')
chunks = [free[i:i + 30] for i in range(0, len(free), 30)]
body = ',\n'.join('      ' + ', '.join(str(x) for x in c) for c in chunks)
src = src.replace(marker, '    [\n' + body + ']')
open(lean, 'w', encoding='utf-8').write(src)
print('wrote', len(free), 'sizes, sum', sum(free))
