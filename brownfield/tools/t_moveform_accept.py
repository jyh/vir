"""t_moveform_accept.py (STATUS-vir row 737, PREDICTIONS-T-MOVEFORM MF4): over every object*/*.ll, T at the HARDENED intake flags
(layer, nodefault, capvar, poison_join, with movechk or movechk_join) WITHOUT and WITH movechk_formed: ACCEPTED/REJECTED per file,
and whether the two outputs (prog, info, table) are identical. Prints one line per file and the counts; exit 0 when every file has
the same verdict both ways and every accepted pair is identical, 1 otherwise.
usage: python3 -I tools/t_moveform_accept.py   (any cwd; the tree is this script's parent directory's parent)"""
import glob
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import llvm2s1 as T  # noqa: E402

root = os.path.dirname(here)
files = sorted(glob.glob(os.path.join(root, 'object*', '*.ll')))
acc = rej = same = bad = 0
for f in files:
    ll = open(f).read()
    row = []
    for form in ('movechk', 'movechk_join'):
        kw = dict(layer=True, nodefault=True, capvar=True, poison_join=True, **{form: True})
        out = []
        for mf in (False, True):
            try:
                out.append(('ACC', T.translate(ll, movechk_formed=mf, **kw)))
            except T.Reject as e:
                out.append(('REJ', str(e)))
        if out[0][0] != out[1][0]:
            bad += 1
            row.append('%s: VERDICT CHANGED %s -> %s' % (form, out[0][0], out[1][0]))
        elif out[0][0] == 'REJ':
            rej += 1
            row.append('%s: REJ both' % form)
        else:
            acc += 1
            ident = repr(out[0][1]) == repr(out[1][1])
            same += ident
            bad += not ident
            row.append('%s: ACC both, %s' % (form, 'identical' if ident else 'DIFFERENT'))
    print('%s\t%s' % (os.path.relpath(f, root), '\t'.join(row)))
print('t_moveform_accept: files %d, pairs %d (accepted %d, rejected %d), accepted pairs identical %d, bad %d'
      % (len(files), 2 * len(files), acc, rej, same, bad))
sys.exit(1 if bad else 0)
