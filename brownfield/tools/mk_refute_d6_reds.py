#!/usr/bin/env python3
"""mk_refute_d6_reds.py — row 548 D6 reds (PREDICTIONS-SUDO-D6-REDS DR6): write the two mutants of Brownfield/RefuteUnescD6.lean
into attempts/. Each changed line is named by its number and its old text (refused if the old text is not there); an output file
that exists is refused.
usage: mk_refute_d6_reds.py
"""
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(here, '..', 'Brownfield', 'RefuteUnescD6.lean')
MUTANTS = {
    # DR6 (a): the stuck index moved (p1 on V2 claimed stuck at user_args[3])
    'RefuteD6MutA.lean': [
        (38, 'theorem p1V2 : stuckAt bV2.length 4 (runIR 500 (.run (tl_unesc_packed_mc bV2.length LuV2 0 kV2) [] [], wst bV2 LuV2)) = true := by',
             'theorem p1V2 : stuckAt bV2.length 3 (runIR 500 (.run (tl_unesc_packed_mc bV2.length LuV2 0 kV2) [] [], wst bV2 LuV2)) = true := by')],
    # DR6 (b): a control claimed stuck (p2 on V2)
    'RefuteD6MutB.lean': [
        (52, '    doneB (runIR 500 (.run (tl_unesc_packed_fixed_mc bV2.length LuV2 0 kV2) [] [], wst bV2 LuV2)) = true ∧',
             '    stuckB (runIR 500 (.run (tl_unesc_packed_fixed_mc bV2.length LuV2 0 kV2) [] [], wst bV2 LuV2)) = true ∧')],
}
lines = open(src, encoding='utf-8').read().split('\n')
for name, edits in MUTANTS.items():
    out = list(lines)
    for n, old, new in edits:
        if out[n - 1] != old:
            sys.exit('%s: line %d is not the expected text' % (name, n))
        out[n - 1] = new
    open(os.path.join(here, '..', 'attempts', name), 'x', encoding='utf-8').write('\n'.join(out))
    print('%s: lines %s changed' % (name, [e[0] for e in edits]))
