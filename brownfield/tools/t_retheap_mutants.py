"""t_retheap_mutants.py (row 817, PREDICTIONS-T-RETHEAP RH3): apply each mutant (R0 the identity control) to a copy of T
in a symlinked mirror (every object* dir and probes/), run its selftest, report the failing arms.
usage (from brownfield/): python3 -I tools/t_retheap_mutants.py "$PWD" SCRATCH_DIR   (SCRATCH_DIR outside the tree)"""
import os, re, subprocess, sys, shutil

BF, OUT = sys.argv[1], sys.argv[2]
SRC = open(os.path.join(BF, 'tools', 'llvm2s1.py')).read()
MUT = {
    'R0': ("def tdisp(st, t, o, nm):", "def tdisp(st, t, o, nm):"),   # the control: the mirror itself must be green
    'R1': ("if pv[1] in heap_names and frees:", "if pv[1] in heap_names and frees and False:"),
    'R2': ("(retheap and pv[1] in heap_names)", "(pv[1] in heap_names)"),
    'R3': ("out = ('ret', ('pair', ('bool', True), pv[2]))",
           "out = ('ret', ('pair', ('bool', True), pv[2] if pv[1] in ptr_params else ('int', 0)))"),
}
for name, (old, new) in MUT.items():
    n = SRC.count(old)
    if n != 1:
        sys.exit('%s: the old text occurs %d times' % (name, n))
    mir = os.path.join(OUT, 'mir-' + name)
    if os.path.isdir(mir):
        shutil.rmtree(mir)
    os.makedirs(os.path.join(mir, 'tools'))
    for d in sorted(os.listdir(BF)):
        if d.startswith('object') or d == 'probes':
            os.symlink(os.path.join(BF, d), os.path.join(mir, d))
    open(os.path.join(mir, 'tools', 'llvm2s1.py'), 'w').write(SRC.replace(old, new))
    p = subprocess.run([sys.executable, '-I', os.path.join(mir, 'tools', 'llvm2s1.py'), '--selftest'], capture_output=True, text=True)
    fails = [l for l in p.stdout.splitlines() if l.startswith('  FAIL')]
    arms = sorted(set(re.match(r'  FAIL (A\d+[a-z]?)', l).group(1) if re.match(r'  FAIL (A\d+[a-z]?)', l) else '?' for l in fails))
    if 'selftest:' not in p.stdout:
        print('%s LAUNCHER DEATH rc=%d: %s' % (name, p.returncode, p.stderr.strip().splitlines()[-1:]))
        continue
    print('%s rc=%d failing checks=%d arms=%s first=%r' % (name, p.returncode, len(fails), arms, fails[0][:200] if fails else None))
