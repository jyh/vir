#!/usr/bin/env python3
"""baseline.py (STATUS-vir row 917): T's outcomes, per t_unchanged mode, on the four .ll files that carry `xor i1 _, true`, under
three configs (off, boolnot, both). Run on T at f9dc064b BEFORE the predictions were pinned; its output is their input.
usage (from brownfield/): python3 -I probes/boolnotlayer/baseline.py [T.py]   (default tools/llvm2s1.py)"""
import importlib.util
import itertools
import os
import sys

B = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


FILES = ['object-NEXT887/obj/cjson_minify_v1710__S1.O0.ll', 'object-NEXT887/obj/cjson_minify_v1710.O0.ll',
         'probes/int/bool_logic.O0.ll', 'probes/voidnot/vn.O0.ll']


def main(argv):
    TU = load(os.path.join(B, 'tools', 't_unchanged.py'), 't_unchanged')
    T = TU.load(argv[1] if len(argv) > 1 else os.path.join(B, 'tools', 'llvm2s1.py'), 'T_base')
    modes = list(itertools.product((False, True), repeat=6))
    for cfg, kw in [('off', {}), ('boolnot', {'boolnot': True}), ('both', {'voidret': True, 'boolnot': True})]:
        for f in FILES:
            src = open(os.path.join(B, f), encoding='utf-8').read()
            acc, rej = {True: 0, False: 0}, {}
            for mode in modes:
                o = TU.outcome(T, src, mode, kw)
                if o[0] == 'ACC':
                    acc[mode[1]] += 1
                else:
                    k = ('layer    ' if mode[1] else 'nonlayer ') + o[1]
                    rej[k] = rej.get(k, 0) + 1
            print('%-8s %-50s ACC layer %2d nonlayer %2d' % (cfg, f, acc[True], acc[False]))
            for k, v in sorted(rej.items()):
                print('            REJ %2d  %s' % (v, k))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
