#!/usr/bin/env python3
"""STATUS-vir row 1024 (PREDICTIONS-STEPS-CARES-Z): Brownfield/S2B/ClosedKjStepsZ.lean, `cares_count_x86j_steps_z` applied to closed
arguments, by substitution in row 1020's ClosedKjSteps.lean (the two theorems' premises are the same text: premises_same.py
cares-z). The form of row 1012's ClosedSvStepsZ.lean (mk_sv_steps_z_read.py). A theorem with no closed instance may be vacuous.
usage (from brownfield/): python3 -I -B probes/steps2/mk_kj_closed_z.py   (refuses an existing output)
"""
c = open('Brownfield/S2B/ClosedKjSteps.lean', encoding='utf-8').read()
assert c.count('import Brownfield.S2B.X86KjSteps\n') == 1 and c.count('cares_count_x86j_steps') == 4, c.count('cares_count_x86j_steps')
c = c.replace('import Brownfield.S2B.X86KjSteps\n', 'import Brownfield.S2B.X86KjStepsZ\n')
c = c.replace('cares_count_x86j_steps', 'cares_count_x86j_steps_z')
old = '  STATUS-vir row 1020 (PREDICTIONS-STEPS-CARES): the premises of'
assert c.count(old) == 1
c = c.replace(old, "  STATUS-vir row 1024 (PREDICTIONS-STEPS-CARES-Z; written by probes/steps2/mk_kj_closed_z.py from row 1020's\n"
                   "  ClosedKjSteps.lean by substitution): the premises of")
with open('Brownfield/S2B/ClosedKjStepsZ.lean', 'x', encoding='utf-8') as f:
    f.write(c)
print('wrote Brownfield/S2B/ClosedKjStepsZ.lean', len(c.splitlines()), 'lines')
