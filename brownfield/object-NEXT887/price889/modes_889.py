"""STATUS-vir row 889: the S2 stand-ins' verdict in EACH D16 mode and in WIDE under each one-region spec, printed one line per
mode (reach_887.py prints at most 6 labels per verdict, so the price's attribution of the 23 refusals is read here, not
inferred). Mode construction as reach_887.py's (D16 and WIDE; the REC one-region key is dn_v1_j's, not re-run here).
usage (from brownfield/): python3 -I object-NEXT887/price889/modes_889.py <file.ll> ..."""
import importlib.util
import itertools
import os
import sys

TP = os.path.abspath(os.path.join('tools', 'llvm2s1.py'))
spec = importlib.util.spec_from_file_location('T', TP)
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
WIDE = dict(layer=True, nodefault=True, capvar=True, movechk=True, poison_join=True, heapcap=True, outtag=True, gepchain=True,
            retheap=True, ptreq=True, intphi=True, liveload=True)
PP = ['ssl', 'buf', 'pi']


def specs(pp):
    out = []
    for b in pp:
        rest = [x for x in pp if x != b]
        for k in range(1, len(rest) + 1):
            out += [f'{b}:{",".join(c)}' for c in itertools.combinations(rest, k)]
    return out


def verdict(ll, kw):
    try:
        T.translate(ll, **kw)
        return 'ACCEPTED'
    except T.Reject as e:
        return 'REJECTED: ' + str(e)[:90]


for path in sys.argv[1:]:
    ll = open(path, encoding='utf-8').read()
    print('===', os.path.basename(path))
    for mc in (False, True):
        for po, la, nd in itertools.product((False, True), repeat=3):
            print('  D16 poison=%d layer=%d nodefault=%d movechk=%d  %s' % (po, la, nd, mc,
                  verdict(ll, dict(poison=po, layer=la, nodefault=nd, movechk=mc))))
    for fc in (False, True):
        for s in [None] + specs(PP):
            kw = dict(WIDE, framecap=fc)
            if s:
                kw['oneregion'] = s
            print('  WIDE framecap=%d one-region=%-12s %s' % (fc, s, verdict(ll, kw)))
