"""t_intag_mutants.py (row 816, PREDICTIONS-T-INTAG IT3): apply each mutant (M0 the identity control) to a copy of T in a
symlinked mirror (every object* dir and probes/), run its selftest, report the failing arms.
usage (from brownfield/): python3 -I tools/t_intag_mutants.py "$PWD" SCRATCH_DIR   (SCRATCH_DIR outside the tree)"""
import os, re, subprocess, sys, shutil

BF, OUT = sys.argv[1], sys.argv[2]
SRC = open(os.path.join(BF, 'tools', 'llvm2s1.py')).read()
MUT = {
    'M0': ("def tdisp(st, t, o, nm):", "def tdisp(st, t, o, nm):"),   # the control: the mirror itself must be green
    'M1': ("[st['cap']['s1'], ('int', -1)], nm + '_f'", "[st['cap']['s1'], o], nm + '_f'"),
    'M2': ("[st['cap']['s%d' % j], o], '%s_%d'", "[st['cap']['s%d' % (K + 1 - j)], o], '%s_%d'"),
    # M3's anchor names the in-tag site's own line (2026-12-08, row 944, evidence's O111 rank 5 LOW 1): row 836's --ptr-eq
    # (98272681) added a second copy of the bare `{x: z if pred == 'eq' …}`, so from then on M3 refused ("occurs 2 times")
    'M3': ("return go(ins, i + 1, dict(env, **{x: z if pred == 'eq' else ('prim', 'not', [z])}), st, lab)",
           "return go(ins, i + 1, dict(env, **{x: z if pred == 'ne' else ('prim', 'not', [z])}), st, lab)"),
    'M4': ("st2 = dict(st, tag=dict(st['tag'], **{p: tv[1]}))", "st2 = dict(st, tag=dict(st['tag']))"),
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
