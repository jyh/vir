"""FY1: the scalars exchanged. FY2: driver_behind without the condition on the room. Both texts from the committed files."""
import sys
B = sys.argv[1]
r = lambda p: open(f'{B}/Brownfield/{p}', encoding='utf-8').read()
c = r('S2B/FnClosedCv.lean')
i, j = c.index('closed_call_behind'), c.index('closed_call_behind Brownfield.S2BX.crc32_x86_fn_steps')
call = c[i:j]
assert call.count('behind crc len') == 1
ops = '\n'.join(l for l in c.split('\n') if l.startswith('open '))
b = r('Behind.lean')
k = b.index('variable {L : Lay3} {k : Nat}')
e = b.index('/-- **driver_behind.** -/')
low = b[k:e]
h = 'theorem lower_ok (hL : L.Ok) (h : 8 * k ≤ L.env0.toNat - L.envLo.toNat) :'
assert low.count(h) == 1
bad = low.replace(h, 'theorem lower_ok (hL : L.Ok) (h : 8 * k ≤ L.env0.toNat) :')
open(sys.argv[2], 'w', encoding='utf-8').write(f'''import Brownfield.S2B.FnClosedCv
namespace Brownfield.S2BX.WitT
{ops}
/-! FY1: one error -/
{call.replace('as crc32_x86_fn_at', 'as fy1').replace('behind crc len', 'behind len crc')}
/-! unchanged: none -/
{call.replace('as crc32_x86_fn_at', 'as fy0')}
end Brownfield.S2BX.WitT
namespace FY2
open VIRC X86 S3 Brownfield.BH
/-! FY2: one error, at `envlo_le_env0` -/
{bad}
end FY2
namespace Same
open VIRC X86 S3 Brownfield.BH
{low}
end Same
''')
