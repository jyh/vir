"""sudo_ret_locate.py (STATUS-vir row 541) — usage: python3 -I tools/sudo_ret_locate.py tools/llvm2s1.py <f>.O0.ll ...
SI1's location, by a second method: the refusal's message names no instruction, so mutate the INPUT at the return only
(`ret ptr %N` -> `ret i64 0`, and the define's `ptr @` return type -> `i64 @`) and run T in all 16 modes. If every run is then
ACCEPTED, the original refusal was at the return. A control mutates nothing and must reproduce the 16 refusals."""
import importlib.util
import itertools
import re
import sys

spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
for path in sys.argv[2:]:
    ll = open(path).read()
    mut, n1 = re.subn(r'^  ret ptr %\w+', '  ret i64 0', ll, flags=re.M)
    mut, n2 = re.subn(r'^define ptr @', 'define i64 @', mut, flags=re.M)
    for label, text in (('control', ll), ('ret-mutant (%d ret, %d define)' % (n1, n2), mut)):
        out = {}
        for movechk in (False, True):
            for mode in itertools.product((False, True), repeat=3):
                try:
                    T.translate(text, *mode, movechk=movechk)
                    out['ACCEPTED'] = out.get('ACCEPTED', 0) + 1
                except T.Reject as e:
                    out['REJECTED: %s' % e] = out.get('REJECTED: %s' % e, 0) + 1
        print(path.rsplit('/', 1)[-1], label, out)
