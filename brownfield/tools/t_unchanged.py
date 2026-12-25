#!/usr/bin/env python3
"""t_unchanged.py — two copies of T, every .ll file, every mode: is every outcome the SAME? (STATUS-vir row 593)

usage: python3 -I tools/t_unchanged.py OLD_T.py NEW_T.py [--new-kw NAME=VALUE ...] [--list]
       (run from brownfield/; the population is object*/*.ll and probes/*/*.ll, sorted)

A mode is one of the 2^6 settings of translate's flags (poison, layer, nodefault, movechk, movechk_join, capvar). For each file and
mode, both copies run; an outcome is ('ACC', repr(prog), repr(info), repr(table), lean_file text) or ('REJ', T's message). A run
DIFFERS when the two outcomes are not equal. `--new-kw NAME=VALUE` passes an extra keyword to the NEW copy's translate only (VALUE
True/False), so a new flag can be driven ON against the old copy (the control: it must make some run differ). Prints one line per
differing (file, mode) with `--list`, then the counts: files, runs, accepted, rejected, differ, and the files that differ.
Exit 0 when no run differs, 1 when some run differs, 2 on a usage error.
"""
import glob
import importlib.util
import itertools
import os
import sys


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def outcome(T, src, mode, kw):
    poison, layer, nodefault, movechk, movechk_join, capvar = mode
    try:
        prog, info, table = T.translate(src, poison=poison, layer=layer, nodefault=nodefault, movechk=movechk,
                                        movechk_join=movechk_join, capvar=capvar, **kw)
    except T.Reject as e:
        return ('REJ', str(e))
    try:
        txt = T.lean_file(prog, info, 'tl_x')
    except Exception as e:   # a printer failure is an outcome too, compared like any other
        txt = 'LEAN_FILE RAISED %s: %s' % (type(e).__name__, e)
    return ('ACC', repr(prog), repr(info), repr(table), txt)


def main(argv):
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    old, new = load(argv[1], 'T_old'), load(argv[2], 'T_new')
    kw = {}
    rest = argv[3:]
    while rest:
        a = rest.pop(0)
        if a == '--new-kw' and rest:
            k, _, v = rest.pop(0).partition('=')
            if v not in ('True', 'False'):
                print('t_unchanged: --new-kw VALUE must be True or False', file=sys.stderr)
                return 2
            kw[k] = (v == 'True')
        elif a == '--list':
            pass
        else:
            print('t_unchanged: unknown argument %r' % a, file=sys.stderr)
            return 2
    files = sorted(glob.glob('object*/*.ll') + glob.glob('probes/*/*.ll'))
    if not files:
        print('t_unchanged: REFUSED, no .ll files from %s (run from brownfield/)' % os.getcwd(), file=sys.stderr)
        return 2
    runs = acc = rej = differ = 0
    dfiles = []
    for f in files:
        src = open(f).read()
        for mode in itertools.product((False, True), repeat=6):
            a, b = outcome(old, src, mode, {}), outcome(new, src, mode, kw)
            runs += 1
            acc += a[0] == 'ACC'
            rej += a[0] == 'REJ'
            if a != b:
                differ += 1
                if f not in dfiles:
                    dfiles.append(f)
                if '--list' in argv:
                    print('DIFFER %s %s old=%s new=%s' % (f, mode, a[0], b[0]))
    print('t_unchanged: files %d, runs %d (old: %d accepted, %d rejected), differ %d' % (len(files), runs, acc, rej, differ))
    print('t_unchanged: files that differ: %s' % (', '.join(dfiles) if dfiles else 'none'))
    return 1 if differ else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
