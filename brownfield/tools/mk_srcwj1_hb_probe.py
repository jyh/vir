#!/usr/bin/env python3
"""mk_srcwj1_hb_probe.py — STATUS-vir row 801 S3b: a per-declaration heartbeat MEASUREMENT of a SrcWj1-form file BEFORE its re-pin
(card stage3-stepper-twin: measure the two-arm blocks before the pin). Not of record.

usage: python3 -I tools/mk_srcwj1_hb_probe.py SRC     (SRC: a generated SrcWj1.lean, e.g. a dry run's; writes
       attempts/SrcWj1HbProbe.lean, opened 'x')

The probe is SRC's text with three changes and nothing else: `import Mathlib.Util.CountHeartbeats` after its import;
`set_option Elab.async false` and `set_option debug.skipKernelTC true` after the `open` line (card count-heartbeats-async: the
reading is then the ELABORATION alone, which is what maxHeartbeats bounds; skipKernelTC is a MEASUREMENT ONLY, unsound by design,
attempts/ only); and `#count_heartbeats in` before every docstring inside the section (each command under maxHeartbeats 0, so no
declaration times out and every one is read). The `#print axioms` lines are dropped (the kernel is skipped). Read the `Used N
heartbeats` lines in file order against the theorem order this tool prints; a reading at or over 200000 is a declaration the
re-pin must not build as is.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, 'attempts', 'SrcWj1HbProbe.lean')


def refuse(msg):
    print('mk_srcwj1_hb_probe: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def main(argv):
    if len(argv) != 2:
        refuse('usage: SRC')
    text = open(argv[1], encoding='utf-8').read()
    imp = 'import Brownfield.S2B.SrcWj0\n'
    opn = 'open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN\n'
    inc = '\ninclude hf hLn\n'
    if text.count(imp) != 1 or text.count(opn) != 1 or text.count(inc) != 1:
        refuse('SRC is not a SrcWj1-form file')
    text = text.replace(imp, imp + 'import Mathlib.Util.CountHeartbeats\n', 1)
    text = text.replace(opn, opn + '\nset_option Elab.async false\nset_option debug.skipKernelTC true\n', 1)
    a = text.index(inc) + len(inc)
    sec, rest = text[:a], text[a:]
    rest = re.sub(r'^/--', '#count_heartbeats in\n/--', rest, flags=re.M)
    rest = re.sub(r'^#print axioms .*\n', '', rest, flags=re.M)
    out = sec + rest
    names = re.findall(r'^theorem (\w+)', rest, re.M)
    if out.count('#count_heartbeats in') != len(names):
        refuse('%d counts for %d theorems' % (out.count('#count_heartbeats in'), len(names)))
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(out)
    print('%s: %d lines; %d counted theorems, in order: %s' % (os.path.relpath(OUT, ROOT), out.count('\n'), len(names),
                                                               ' '.join(names)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
