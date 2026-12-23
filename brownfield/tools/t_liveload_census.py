"""t_liveload_census.py (row 837, PREDICTIONS-T-LIVELOAD LL4): the control t_unchanged cannot give for --live-load. Over every
object*/*.ll and probes/*/*.ll (sorted), in modes {} and (layer, nodefault, capvar), with the BASE flags ptreq + intphi on:

  --predict T.py   on the UNCHANGED T: the files whose first refusal is "use of %x with no value in this block" where %x is
                   defined in the file by a LOAD from a promoted scalar slot (`%x = load T, ptr %s` with `%s = alloca` of iN or
                   ptr): the files B4 may move. Each is printed with its %x and slot.
  T.py             on the NEW T: each file's outcome under the base flags without vs with liveload; prints each file whose
                   outcome differs, then the set, which the reader compares against --predict's

usage (from brownfield/): python3 -I tools/t_liveload_census.py [--predict] tools/llvm2s1.py   (rc 0 always)
An outcome is ('ACC', repr(prog), repr(info)) or ('REJ', T's message), t_unchanged's form.
"""
import glob
import importlib.util
import re
import sys

BASE = {'ptreq': True, 'intphi': True}
MODES = (('{}', {}), ('{layer,nodefault,capvar}', {'layer': True, 'nodefault': True, 'capvar': True}))


def load(path):
    spec = importlib.util.spec_from_file_location('T', path)
    T = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(T)
    return T


def outcome(T, src, **kw):
    try:
        p, i, _ = T.translate(src, **kw)
        return ('ACC', repr(p), repr(i))
    except T.Reject as e:
        return ('REJ', str(e))


def main():
    predict = '--predict' in sys.argv
    T = load([a for a in sys.argv[1:] if a != '--predict'][0])
    files = sorted(glob.glob('object*/*.ll') + glob.glob('probes/*/*.ll'))
    for mname, kw in MODES:
        kw = dict(kw, **BASE)
        if predict:
            hits = []
            for f in files:
                src = open(f).read()
                o = outcome(T, src, **kw)
                m = re.match(r'use of %([\w.]+) with no value in this block', o[1]) if o[0] == 'REJ' else None
                if not m:
                    continue
                x = m.group(1)
                d = re.search(r'^\s*%' + re.escape(x) + r' = load (\S+), ptr %([\w.]+)', src, re.M)
                if d and re.search(r'^\s*%' + re.escape(d.group(2)) + r' = alloca (i\d+|ptr)\b', src, re.M):
                    hits.append('%s (%%%s from slot %%%s)' % (f, x, d.group(2)))
            print('PREDICT %s +ptreq+intphi: refused at a live slot load: %d: %s' % (mname, len(hits), ', '.join(hits) or 'none'))
            continue
        diff = []
        for f in files:
            src = open(f).read()
            a, b = outcome(T, src, **kw), outcome(T, src, **dict(kw, liveload=True))
            if a != b:
                diff.append(f)
                print('DIFFERS %s %s: %s -> %s' % (mname, f, a[0] + (': ' + a[1][:100] if a[0] == 'REJ' else ''),
                                                   b[0] + (': ' + b[1][:100] if b[0] == 'REJ' else '')))
        print('CENSUS %s +ptreq+intphi, liveload: files %d, differ %d: %s' % (mname, len(files), len(diff), ', '.join(diff) or 'none'))


if __name__ == '__main__':
    main()
