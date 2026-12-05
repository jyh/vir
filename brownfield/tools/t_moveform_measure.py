"""t_moveform_measure.py (STATUS-vir row 737, PREDICTIONS-T-MOVEFORM): the formed-pointer fixtures at the HARDENED intake flags exactly (row 733's usage: --layer --no-default --movechk
--cap-var --poison-join), and with --movechk-join in place of --movechk. Prints ACCEPTED/REJECTED and the run on a 16-cell region.
usage: python3 -I tools/t_moveform_measure.py BROWNFIELD_DIR"""
import os
import sys

bf = sys.argv[1]
sys.path.insert(0, os.path.join(bf, 'tools'))
import llvm2s1 as T  # noqa: E402

Hs = {j: (37 * j + 11) % 256 for j in range(16)}
d = os.path.join(bf, 'probes', 'movechk_formed')
for nm in sorted(f[:-6] for f in os.listdir(d) if f.endswith('.O0.ll')):
    ll = open(os.path.join(d, nm + '.O0.ll')).read()
    for label, kw in (('hardened', dict(layer=True, nodefault=True, movechk=True, capvar=True, poison_join=True)),
                      ('hardened-join', dict(layer=True, nodefault=True, movechk_join=True, capvar=True, poison_join=True))):
        try:
            prog, info, _ = T.translate(ll, **kw)
            args = {'p': ('cap', 0)}
            r = T.interp(prog, args, {'H': dict(Hs), 'R': {0: 16}})
            out = '%s %s' % (r[0], str(r[1])[:70])
        except T.Reject as e:
            out = 'REJECTED %s' % str(e)[:70]
        except Exception as e:  # an interp that needs the cap as a Γ₀ variable under capvar is reported, not hidden
            out = 'ERROR %s: %s' % (type(e).__name__, str(e)[:70])
        print(f'{nm:14s} {label:14s} {out}')
