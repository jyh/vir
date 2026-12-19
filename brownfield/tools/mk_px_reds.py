"""mk_px.py FieldReads.lean OUT: the part on operands, twice, each copy with one change (PX1, PX2), and once unchanged (PX0)."""
import sys
t = open(sys.argv[1], encoding='utf-8').read()
a, b = t.index('def mkTake '), t.index('theorem optL_eval')
part = t[a:b]
for s, e in (('def optC ', '/-! ## Operands -/'),):
    part = part[:part.index(s)] + part[part.index(e):]
DROP, TAKE = '.slice (off + min n len) (len - n)', '.slice off (min n len)'
assert part.count(DROP) == 1 and part.count(TAKE) == 1
out = 'import Brownfield.StepsRun\nopen VIRC S3 X86 K7 Brownfield.NS\n'
for n, p in (('PX0', part), ('PX1', part.replace(DROP, '.slice (off + min n len) len')), ('PX2', part.replace(TAKE, '.slice off n'))):
    out += f'\nnamespace {n}\n{p}\nend {n}\n'
open(sys.argv[2], 'w', encoding='utf-8').write(out)
ns = None
for i, l in enumerate(out.split('\n'), 1):
    if l.startswith('namespace '): ns = l.split()[1]
    if l.startswith('theorem '): print(i, ns, l.split()[1])
