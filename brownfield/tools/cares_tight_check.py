#!/usr/bin/env python3
"""tools/cares_tight_check.py — STATUS-vir row 709 step 6 S6c design check (no Lean; run before the pin).
usage: python3 -I tools/cares_tight_check.py <this tools dir>
The writer model (cares_xm_native.model) in a room of EXACTLY |(enc s).1| (the Lean spec, transcribed in cares_enc_check), on
cares_native's population: it must return enc's value and write (enc s).1 on every name (the room suffices), and one byte less
must fault on every name whose output is nonempty (the room is tight)."""
import sys
sys.path.insert(0, sys.argv[1])
import cares_native as CN  # noqa: E402
import cares_xm_native as X  # noqa: E402
from cares_enc_check import enc  # noqa: E402


def main():
    bad = below = nonempty = 0
    pop = CN.names()
    for nm in pop:
        out, ok = enc(nm)
        mo = X.model(nm, len(out))
        exp = len(out) if ok else -1
        if mo[0] != 'DONE' or mo[1] != exp or mo[2][:len(out)] != out:
            bad += 1
        if out:
            nonempty += 1
            below += X.model(nm, len(out) - 1)[0] == 'FAULT'
    print('room |(enc s).1|: %d names, %d disagree with enc; one byte less faults on %d of the %d with nonempty output'
          % (len(pop), bad, below, nonempty))
    return 0 if bad == 0 and below == nonempty else 1


if __name__ == '__main__':
    sys.exit(main())
