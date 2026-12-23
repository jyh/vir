#!/usr/bin/env python3
"""dn_x86_census_mutants.py — STATUS-vir row 847. Backward mutants for tools/dn_x86_census.py's own arms (D4, D5; D1–D3 are
tools/cares_whole_x86_census.py's machinery, whose mutants M1–M3 are in cares_whole_x86_census_mutants.py): each mutant in its
own symlinked mirror of brownfield/, the census file a mutated copy; run --selftest; report rc and the FAIL lines. Each mutant
must red exactly its predicted arms.
usage: python3 -I tools/dn_x86_census_mutants.py BROWNFIELD_DIR SCRATCH_DIR   (mirrors are made under SCRATCH_DIR)"""
import os
import shutil
import subprocess
import sys

BF = sys.argv[1]
SCR = sys.argv[2]
SRC = open(os.path.join(BF, 'tools', 'dn_x86_census.py')).read()
MUTANTS = [
    ('N1 own family in the population', "    return CW.population() + [entry(n) for n in X86_LATER]\n",
     "    return CW.population() + [entry(n) for n in X86_LATER + ('dn_v1_j',)]\n", 'D4'),
    ('N2 a parameter is PLAIN only when never wrapped', "    return [nm for nm, uses, wrapped in ps if uses != wrapped]",
     "    return [nm for nm, uses, wrapped in ps if wrapped == 0]", 'D5'),
]
for label, old, new, arm in MUTANTS:
    assert SRC.count(old) == 1, (label, SRC.count(old))
    root = os.path.join(SCR, 'mirror-' + label.split()[0])
    if os.path.exists(root):
        shutil.rmtree(root)
    os.makedirs(os.path.join(root, 'tools'))
    for e in os.listdir(BF):
        if e != 'tools':
            os.symlink(os.path.join(BF, e), os.path.join(root, e))
    for e in os.listdir(os.path.join(BF, 'tools')):
        if e != 'dn_x86_census.py':
            os.symlink(os.path.join(BF, 'tools', e), os.path.join(root, 'tools', e))
    open(os.path.join(root, 'tools', 'dn_x86_census.py'), 'x').write(SRC.replace(old, new))
    p = subprocess.run([sys.executable, '-I', os.path.join(root, 'tools', 'dn_x86_census.py'), '--selftest'],
                       capture_output=True, text=True)
    fails = [l for l in p.stdout.splitlines() if l.startswith('SELFTEST FAIL D')]
    arms = sorted({l.split()[2].rstrip(':') for l in fails})
    print('%s: rc=%d, FAIL arms %s, predicted %s -> %s' % (label, p.returncode, arms, arm,
                                                           'RED AS PREDICTED' if arms == arm.split('+') else 'MISSED'))
    for l in fails:
        print('   ', l[:160])
    if p.stderr.strip():
        print('    stderr:', p.stderr.strip()[-300:])
