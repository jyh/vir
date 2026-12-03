#!/usr/bin/env python3
"""mk_sumcopy_x86_red.py — STATUS-vir row 596 stage 4 (PREDICTIONS-SUMCOPY-X86 SX6): write the pinned red, never by hand.

usage: python3 -I tools/mk_sumcopy_x86_red.py      (any cwd; paths from this file's location)
attempts/X86SfMutV.lean = Brownfield/S2B/X86Sf.lean with ONE line deleted: the value `rw [(sf_value_typed …).1] at h`. Every other
byte is kept. Pinned: ONE error, at sumcopy_x86's final `exact ⟨mm, h⟩`; 0 in sf_noFaultP. The output must not exist (opened 'x').
"""
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'X86Sf.lean')
OUT = os.path.join(ROOT, 'attempts', 'X86SfMutV.lean')
NEEDLE = '  rw [(sf_value_typed '


def main():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    hits = [i for i, l in enumerate(lines) if l.startswith(NEEDLE)]
    if len(hits) != 1:
        raise SystemExit('REFUSED: the value rw line occurs %d times' % len(hits))
    gone = lines.pop(hits[0])
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    print('%s: deleted line :%d (%s…)' % (os.path.relpath(OUT, ROOT), hits[0] + 1, gone.strip()[:40]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
