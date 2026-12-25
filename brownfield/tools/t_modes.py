"""t_modes.py — run T on one .ll in all 8 modes (poison, layer, nodefault; movechk off and on) and print each outcome.

usage: python3 -I tools/t_modes.py <path to llvm2s1.py> <file.ll>
Prints one line per mode: `(poison, layer, nodefault) movechk=B: ACCEPTED` or `…: REJECTED: <T's message>`, then a count.
Rows 529 and 535 ran T per mode by hand or inside a fixture checker; this is the same loop for an intake census (row 541).
"""
import importlib.util
import itertools
import sys

spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
ll = open(sys.argv[2]).read()
acc = rej = 0
for movechk in (False, True):
    for mode in itertools.product((False, True), repeat=3):
        try:
            T.translate(ll, *mode, movechk=movechk)
            acc += 1
            print('%s movechk=%s: ACCEPTED' % (mode, movechk))
        except T.Reject as e:
            rej += 1
            print('%s movechk=%s: REJECTED: %s' % (mode, movechk, e))
print('t_modes: %d accepted, %d rejected of %d' % (acc, rej, acc + rej))
