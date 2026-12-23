"""Fill a land-every-input template from the row-527 probe's log (PREDICTIONS-TARGET-LANDALL LA1).

usage: gen_sizes3.py PROBE_LOG LD1_LOG TEMPLATE OUT DELTA
PROBE_LOG is attempts/LandAllProbe.lean's build log. After its last 'Build completed successfully' it takes, in order:
  - the first bracketed list after a 'fun a b =>' line: main's sizes at free a and b;
  - the first scalar line 'fun a b => N': main's sum;
  - the next six bare-numeral lines: entry stub, FAULT, OVF and RES bytes, the table's length, the sum of gsz over the table.
LD1_LOG is row 524's probe log (bf-078). Its second 'fun a b => N' scalar is LD1's whole-code sum.
Every expectation comes from the logs. It REFUSES (exit 1) unless: main's list is all numerals in {1, 5, 6, 15}, has at most
100 entries and sums to main's sum; the six pieces add to LD1's sum; and TEMPLATE holds '--SIZES-MAIN-L--' exactly once,
'NMAIN' exactly twice and 'TOTAL' exactly twice. It writes OUT with TOTAL := LD1's sum + DELTA (DELTA -1 writes the red).
It prints what it checked."""
import re
import sys

probe_log, ld1_log, template, out, delta = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])


def tail(path):
    t = open(path, encoding='utf-8').read()
    return t[t.rindex('Build completed successfully'):]


p = tail(probe_log)
m = re.search(r'^fun a b =>\s*\[([0-9,\s]+)\]', p, re.M)
if not m:
    sys.exit('REFUSED: no free list after "fun a b =>"')
main = [int(x) for x in m.group(1).replace('\n', ' ').split(',')]
scal = [int(x) for x in re.findall(r'^fun a b => ([0-9]+)$', p, re.M)]
bare = [int(x) for x in re.findall(r'^([0-9]+)$', p, re.M)]
if len(scal) < 1 or len(bare) < 6:
    sys.exit(f'REFUSED: scalars {len(scal)} bare {len(bare)}')
nmain = scal[0]
stub, f, o, r, tlen, tsum = bare[:6]
ld1 = [int(x) for x in re.findall(r'^fun a b => ([0-9]+)$', tail(ld1_log), re.M)]
if len(ld1) < 2:
    sys.exit(f'REFUSED: LD1 scalars {len(ld1)}')
ld1sum = ld1[1]
total = stub + f + o + r + nmain + tsum
print(f'main: {len(main)} sizes, values {sorted(set(main))}, sum {sum(main)} (log {nmain})')
print(f'pieces: stub {stub} FAULT {f} OVF {o} RES {r} main {nmain} table {tsum} (table length {tlen}) -> {total}; LD1 {ld1sum}')
ok = (set(main) <= {1, 5, 6, 15} and len(main) <= 100 and sum(main) == nmain and total == ld1sum)
if not ok:
    sys.exit('REFUSED: a check failed')
src = open(template, encoding='utf-8').read()
counts = (src.count('--SIZES-MAIN-L--'), src.count('NMAIN'), src.count('TOTAL'))
if counts != (1, 2, 2):
    sys.exit(f'REFUSED: marker counts {counts}, want (1, 2, 2)')
chunks = [main[i:i + 30] for i in range(0, len(main), 30)]
body = ',\n'.join('      ' + ', '.join(str(x) for x in c) for c in chunks)
src = src.replace('--SIZES-MAIN-L--', '    [\n' + body + ']').replace('NMAIN', str(nmain)).replace('TOTAL', str(ld1sum + delta))
open(out, 'w', encoding='utf-8').write(src)
print(f'wrote {out}: {len(main)} sizes, NMAIN {nmain}, TOTAL {ld1sum + delta} (LD1 {ld1sum}, delta {delta})')
