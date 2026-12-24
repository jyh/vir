#!/usr/bin/env python3
"""tools/cares_fault_room.py: row 1081, for a price (no Lean). Where does the writer of c-ares 1.11.0 (CVE-2016-5180) leave its memory?
usage: python3 -I -B tools/cares_fault_room.py <this tools dir>
cares_tight_check.py asked one room below the tight one. Here EVERY room from 0 to |out| + 1 is asked, on the same names:
the claim is that the writer faults if and only if the room is below |(enc s).1|, and then at a write to the first cell behind
the room. Then the room that 1.11.0 itself computes, and the same names in a region that holds no NUL behind them.
The model is cares_xm_native.model, compared with the C by that file; the last part reads through a copy of it without the NUL."""
import sys
sys.path.insert(0, sys.argv[1])
import cares_native as CN  # noqa: E402
import cares_xm_native as X  # noqa: E402
from cares_enc_check import enc  # noqa: E402


class NoNul(list):
    """A name whose region ends with its last byte: the model's `name + [0]` adds nothing."""
    def __add__(self, other):
        return list(self)


def main():
    pop = CN.names()
    cases = wrong = faults = 0
    own = own_f = own_over = 0
    verd = {}
    for nm in pop:
        out, _ = enc(nm)
        n = len(out)
        for room in range(n + 2):
            cases += 1
            r = X.model(nm, room)
            faults += r[0] == 'FAULT'
            want = r == ('FAULT', 'WRITE', 'out', room) if room < n else r[0] == 'DONE'
            wrong += not want
        own += 1
        c = CN.count_p1(nm)
        r = X.model(nm, c)
        own_f += r[0] == 'FAULT'
        own_over += n > c
        s = X.model(NoNul(nm), n + 2)
        k = s[:2] if s[0] == 'FAULT' else ('DONE', 'returns -1' if s[1] == -1 else 'returns a length')
        verd[k] = verd.get(k, 0) + 1
    print('every room 0..|out|+1: %d names, %d cases, %d faults; %d cases against "faults iff room < |out|, at the write of cell `room`"'
          % (len(pop), cases, faults, wrong))
    print('the room that 1.11.0 computes: %d names, %d fault, |out| is over the room on %d' % (own, own_f, own_over))
    print('no NUL in the region of the name: %s' % sorted(verd.items()))
    return 0 if wrong == 0 and own_f == own_over and faults and faults < cases else 1


if __name__ == '__main__':
    sys.exit(main())
