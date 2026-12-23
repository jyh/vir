#!/usr/bin/env python3
"""mk_dn_x86_mutants.py — STATUS-vir row 851: the red-first control of tools/mk_dn_x86.py's binder-collision refusal.

usage: python3 -I tools/mk_dn_x86_mutants.py OUTDIR      (OUTDIR must not exist; the mutant writes nothing when it refuses)

M1: the x86 template's code-base binder named `base` again (W's and the c-ares whole's name, mk_unesc_w_x86.py): musl's
    parameter `base : Int` would be SHADOWED by `{base : W}` in every binder after it. The generator is exec'd from its own path
    (so it reads the tree's files) with ONE change to its name set. Expected: rc 2 and a refusal naming ['base'].
"""
import os
import sys

GEN = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'mk_dn_x86.py')


def main(argv):
    if len(argv) != 2 or os.path.exists(argv[1]):
        print(__doc__)
        return 2
    src = open(GEN, encoding='utf-8').read()
    old = "'ilen', 'xbase',"
    if src.count(old) != 1:
        print('M1: anchor occurs %d times' % src.count(old))
        return 5
    g = {'__name__': 'mutant', '__file__': GEN}
    exec(compile(src.replace(old, "'ilen', 'base',"), GEN, 'exec'), g)
    try:
        rc = g['main'](['mk_dn_x86.py', '--outdir', argv[1]])
    except SystemExit as e:
        rc = e.code
    wrote = os.path.exists(argv[1])
    print('M1 (code base named base): rc=%s, outdir written: %s -> %s' %
          (rc, wrote, 'RED as expected' if rc == 2 and not wrote else 'NOT RED'))
    return 0 if rc == 2 and not wrote else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
