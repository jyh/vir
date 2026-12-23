#!/usr/bin/env python3
"""STATUS-vir row 1024 (PREDICTIONS-STEPS-CARES-Z): Brownfield/S2B/ClosedKjStepsZ.lean, `cares_count_x86j_steps_z` applied to closed
arguments, by substitution in row 1020's ClosedKjSteps.lean (the two theorems' premises are the same text: premises_same.py
cares-z). The form of row 1012's ClosedSvStepsZ.lean (mk_sv_steps_z_read.py). A theorem with no closed instance may be vacuous.
Modes (rows 1029 and 1030, PREDICTIONS-STEPS-CARES-PA-Z), as the first argument: `plain` (ClosedKvSteps.lean -> ClosedKvStepsZ.lean)
and `a1` (ClosedKA1jSteps.lean -> ClosedKA1jStepsZ.lean); without one, c-ares's, whose output is unchanged.
usage (from brownfield/): python3 -I -B probes/steps2/mk_kj_closed_z.py [plain|a1]   (refuses an existing output)
"""
import sys

MODES = {
    'cares': dict(src='ClosedKjSteps', inst='X86KjSteps', steps='cares_count_x86j_steps', row='1024', pin='PREDICTIONS-STEPS-CARES-Z',
                  orow='1020', opin='PREDICTIONS-STEPS-CARES'),
    'plain': dict(src='ClosedKvSteps', inst='X86KvSteps', steps='cares_count_x86_steps', row='1029', pin='PREDICTIONS-STEPS-CARES-PA-Z',
                  orow='1021', opin='PREDICTIONS-STEPS-CARES-PLAIN'),
    'a1': dict(src='ClosedKA1jSteps', inst='X86KA1jSteps', steps='cares_count_a1_x86j_steps', row='1030',
               pin='PREDICTIONS-STEPS-CARES-PA-Z', orow='1022', opin='PREDICTIONS-STEPS-CARES-A1'),
}
M = MODES[sys.argv[1] if len(sys.argv) > 1 else 'cares']
c = open(f"Brownfield/S2B/{M['src']}.lean", encoding='utf-8').read()
imp = f"import Brownfield.S2B.{M['inst']}\n"
assert c.count(imp) == 1 and c.count(M['steps']) == 4, c.count(M['steps'])
c = c.replace(imp, f"import Brownfield.S2B.{M['inst']}Z\n")
c = c.replace(M['steps'], M['steps'] + '_z')
old = f"  STATUS-vir row {M['orow']} ({M['opin']}): the premises of"
assert c.count(old) == 1
c = c.replace(old, f"  STATUS-vir row {M['row']} ({M['pin']}; written by probes/steps2/mk_kj_closed_z.py from row {M['orow']}'s\n"
                   f"  {M['src']}.lean by substitution): the premises of")
with open(f"Brownfield/S2B/{M['src']}Z.lean", 'x', encoding='utf-8') as f:
    f.write(c)
print(f"wrote Brownfield/S2B/{M['src']}Z.lean", len(c.splitlines()), 'lines')
