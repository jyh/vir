"""t_retheap_census.py (row 817, PREDICTIONS-T-RETHEAP RH4): the control t_unchanged cannot run for --ret-heap (the flag acts only
with heapcap, which t_unchanged never sets). Over every object*/*.ll and probes/*/*.ll (sorted), in mode (layer, nodefault, capvar,
heapcap), T's outcome without and with retheap; prints each file whose outcome differs, then the counts.
usage (from brownfield/): python3 -I tools/t_retheap_census.py tools/llvm2s1.py   (rc 0 always; the reader compares the list)
An outcome is ('ACC', repr(prog), repr(info)) or ('REJ', T's message), t_unchanged's form.
"""
import glob
import importlib.util
import sys


def outcome(T, src, **kw):
    try:
        p, i, _ = T.translate(src, layer=True, nodefault=True, capvar=True, heapcap=True, **kw)
        return ('ACC', repr(p), repr(i))
    except T.Reject as e:
        return ('REJ', str(e))


def main():
    spec = importlib.util.spec_from_file_location('T', sys.argv[1])
    T = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(T)
    files = sorted(glob.glob('object*/*.ll') + glob.glob('probes/*/*.ll'))
    diff = []
    for f in files:
        src = open(f).read()
        a, b = outcome(T, src), outcome(T, src, retheap=True)
        if a != b:
            diff.append(f)
            print('DIFFERS %s: %s -> %s' % (f, a[0] + (': ' + a[1] if a[0] == 'REJ' else ''), b[0] + (': ' + b[1][:120] if b[0] == 'REJ' else '')))
    print('t_retheap_census: files %d, differ %d: %s' % (len(files), len(diff), ', '.join(diff) or 'none'))


if __name__ == '__main__':
    main()
