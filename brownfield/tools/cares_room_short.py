#!/usr/bin/env python3
"""cares_room_short.py: by how many cells the room that c-ares 1.11.0 computes for a name is too short, on the names of cares_native.py (row 1088, the read of RESULTS-CARES-FAULT.md).

usage: python3 -I -B tools/cares_room_short.py      (any cwd; writes nothing)      about a second

Why: `wv_fault_small` and `wvc_fault` leave out a name that lies less than |out| cells behind the start of a buffer that is too short. If the room is short by d cells, a name that is apart from the buffer is left out only if it begins in one of the d cells behind it.
`out` is what `enc` of cares_enc_check.py writes, the Python copy of the Lean specification; the room is `count_p1` of cares_native.py, 1.11.0's count.
Exit 0 iff the room is short by one cell or not at all on every name, short on 191, and the answer is not -1 on any of these.
LIMITS: a count over 5,471 names and no proof; the names are up to 6 bytes over four values, and ten long ones.
"""
import collections
import os
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))


def main():
    sys.path.insert(0, here)
    sys.argv = [sys.argv[0], here]                        # cares_enc_check.py reads the folder of the tools from there
    import cares_native as CN
    from cares_enc_check import enc
    P = CN.names()
    short = collections.Counter(max(0, len(enc(n)[0]) - CN.count_p1(n)) for n in P)
    bad = sum(1 for n in P if len(enc(n)[0]) > CN.count_p1(n) and not enc(n)[1])
    print('names %d; the room of 1.11.0 is too short by: %s; the answer is -1 on %d of the short ones' % (len(P), ', '.join('%d cells on %d' % x for x in sorted(short.items())), bad))
    ok = len(P) == 5471 and set(short) == {0, 1} and short[1] == 191 and bad == 0
    print('CARES-ROOM-SHORT-END', 'ok' if ok else 'NOT AS SAID')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 1:
        sys.exit(__doc__)
    sys.exit(main())
