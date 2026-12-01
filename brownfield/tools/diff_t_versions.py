#!/usr/bin/env python3
"""diff_t_versions.py — row 531 (PREDICTIONS-T-ADLER TA2): two T's on every .ll already in the tree, in every mode.

usage: diff_t_versions.py OLD_llvm2s1.py NEW_llvm2s1.py [--plant PATH]   (rc 0 all identical, 1 any differ)
For each .ll under brownfield/object/ and brownfield/probes/ (probes/adler/ excluded: row 531's own new fixtures), and each of the 8
modes (poison, layer, nodefault) in {False, True}^3, it runs both T's `translate` and compares the full result (the program, the
info dict and the line table, by repr) or, on a refusal, the message. It prints the population and the count that differ.
--plant PATH adds one extra .ll to the population, to show the comparison can fail.
--wide (row 542, PREDICTIONS-T-SUDO TS4): the population is object/, every probe directory except probes/sudo (row 542's own
fixtures), object-ADLER/ and object-STRLCPY/, and each file runs in 16 modes (movechk off and on). Without --wide, the population
and the 8 modes are as before.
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


old, new = load(sys.argv[1], 'Told'), load(sys.argv[2], 'Tnew')
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(here, '..')
files = sorted(glob.glob(os.path.join(root, 'object', '*.ll')) + glob.glob(os.path.join(root, 'probes', '**', '*.ll'), recursive=True))
files = [f for f in files if os.sep + 'adler' + os.sep not in f]
# row 535 (PREDICTIONS-T-STRLCPY SL4): probes/strlcpy holds that row's own fixtures, which the old T refuses, as probes/adler did
files = [f for f in files if os.sep + 'strlcpy' + os.sep not in f]
# row 531 Add. 1 (evidence READ-531 Q1): object-ADLER's V2.nonuw is the one row-529 file the old T accepts, so it belongs here
files.append(os.path.join(root, 'object-ADLER', 'adler32_z_V2.nonuw.ll'))
wide = '--wide' in sys.argv
if wide:
    files = sorted(glob.glob(os.path.join(root, 'object', '*.ll')) + glob.glob(os.path.join(root, 'probes', '**', '*.ll'), recursive=True)
                   + glob.glob(os.path.join(root, 'object-ADLER', '*.ll')) + glob.glob(os.path.join(root, 'object-STRLCPY', '*.ll')))
    files = [f for f in files if os.sep + 'sudo' + os.sep not in f]
if '--plant' in sys.argv:
    files.append(sys.argv[sys.argv.index('--plant') + 1])


def run(T, text, mode):
    try:
        if len(mode) == 4:   # --wide: movechk as the fourth axis
            return ('ok', repr(T.translate(text, poison=mode[0], layer=mode[1], nodefault=mode[2], movechk=mode[3])))
        return ('ok', repr(T.translate(text, poison=mode[0], layer=mode[1], nodefault=mode[2])))
    except T.Reject as e:
        return ('rej', str(e))


n = d = acc = 0
for f in files:
    text = open(f).read()
    for mode in itertools.product((False, True), repeat=4 if wide else 3):
        a, b = run(old, text, mode), run(new, text, mode)
        n += 1
        acc += a[0] == 'ok'
        if a != b:
            d += 1
            print('DIFFER %s mode=%s: old %s / new %s' % (os.path.relpath(f, root), mode, a[0], b[0]))
print('diff_t_versions: %d files x %d modes = %d runs (%d accepted by the old T); %d differ' % (len(files), 16 if wide else 8, n, acc, d))
sys.exit(1 if d else 0)
