"""cares_whole_x86_census_mutants.py — STATUS-vir row 798. Backward mutants for tools/cares_whole_x86_census.py: each mutant in its own symlinked mirror of brownfield/, the census file a
mutated copy; run --selftest; report rc and the FAIL lines. Each mutant must red exactly its predicted arms.
usage: python3 -I tools/cares_whole_x86_census_mutants.py BROWNFIELD_DIR SCRATCH_DIR   (mirrors are made under SCRATCH_DIR)"""
import os
import shutil
import subprocess
import sys

# Both paths are made absolute, and a MISSED mutant exits 1 (2026-12-08, row 944, evidence's O111 rank 5 NOTE 4): given a
# relative BROWNFIELD_DIR every mirror symlink dangled, and the run printed 5/5 MISSED with rc 0.
BF = os.path.abspath(sys.argv[1])
SCR = os.path.abspath(sys.argv[2])
missed = 0
SRC = open(os.path.join(BF, 'tools', 'cares_whole_x86_census.py')).read()
MUTANTS = [
    ('M1 no NEW verdict', "        if s and not carriers:\n            v = 'NEW'", "        if False:\n            v = 'NEW'", 'X1'),
    ('M2 carriers off by one', "        carriers = sum(1 for c in pop.values() if c.get(f, 0) > 0)",
     "        carriers = sum(1 for c in pop.values() if c.get(f, 0) > 0) - 1", 'X1+X2'),
    ('M3 CP1 refusal dropped', "    if not ok:\n        raise SystemExit('REFUSED (CP1)", "    if False:\n        raise SystemExit('REFUSED (CP1)", 'X3'),
    ('M4 letOp not counted', "        cnt['code:letOp:' + op_name(c[1])] += 1", "        pass", 'X4'),
    # row 848: the selection before the fix (every EXTRA entry but the two cares_whole terms)
    ('M5 population by exclusion', "    rows = [r for r in CP.EXTRA if r[0] == os.path.basename(r[3])[3:-len('.lean')]]",
     "    rows = [r for r in CP.EXTRA if not r[0].startswith('cares_whole')]", 'X5'),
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
        if e != 'cares_whole_x86_census.py':
            os.symlink(os.path.join(BF, 'tools', e), os.path.join(root, 'tools', e))
    open(os.path.join(root, 'tools', 'cares_whole_x86_census.py'), 'x').write(SRC.replace(old, new))
    p = subprocess.run([sys.executable, '-I', os.path.join(root, 'tools', 'cares_whole_x86_census.py'), '--selftest'],
                       capture_output=True, text=True)
    fails = [l for l in p.stdout.splitlines() if l.startswith('SELFTEST FAIL X')]
    arms = sorted({l.split()[2].rstrip(':') for l in fails})
    missed += arms != arm.split('+')
    print('%s: rc=%d, FAIL arms %s, predicted %s -> %s' % (label, p.returncode, arms, arm,
                                                           'RED AS PREDICTED' if arms == arm.split('+') else 'MISSED'))
    for l in fails:
        print('   ', l[:160])
    if p.stderr.strip():
        print('    stderr:', p.stderr.strip()[-300:])
print('mutants: %d of %d MISSED' % (missed, len(MUTANTS)))
sys.exit(1 if missed else 0)
