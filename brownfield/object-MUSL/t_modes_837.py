"""row 837 (PREDICTIONS-T-LIVELOAD LL5): T on one .ll in its 16 default modes (tools/t_modes.py's loop) with the four rules ON:
oneregion='base:end,src', ptreq, intphi, liveload. Prints one line per mode, then the count.
usage (from brownfield/): python3 -I object-MUSL/t_modes_837.py tools/llvm2s1.py object-MUSL/<f>.O0.ll"""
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
            T.translate(ll, *mode, movechk=movechk, oneregion='base:end,src', ptreq=True, intphi=True, liveload=True)
            acc += 1
            print('%s movechk=%s: ACCEPTED' % (mode, movechk))
        except T.Reject as e:
            rej += 1
            print('%s movechk=%s: REJECTED: %s' % (mode, movechk, e))
print('t_modes_837: %d accepted, %d rejected of %d' % (acc, rej, acc + rej))
