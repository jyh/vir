"""t_dnrules_mutants.py (row 836, PREDICTIONS-T-DNRULES DR5): apply each mutant (D0 the identity control) to a copy of T in a
symlinked mirror (every object* dir and probes/), run its selftest, report the failing arms. t_retheap_mutants.py's form.
usage (from brownfield/): python3 -I tools/t_dnrules_mutants.py "$PWD" SCRATCH_DIR   (SCRATCH_DIR outside the tree)
Each mutant's old text must occur exactly once in T, or the run stops (a mutant that edits nothing is no mutant)."""
import os, re, subprocess, sys, shutil

BF, OUT = sys.argv[1], sys.argv[2]
SRC = open(os.path.join(BF, 'tools', 'llvm2s1.py')).read()
MUT = {
    'D0': ("def tdisp(st, t, o, nm):", "def tdisp(st, t, o, nm):"),   # the control: the mirror itself must be green
    # B1: a shared parameter's offset enters as 0 (end and src read as base itself)
    'D1': ("bounds it)\n            init.append(('var', 'ARG_' + n))", "bounds it)\n            init.append(('int', 0))"),
    # B2: the cross-region refusal dropped (two regions compare their offsets)
    'D2': ("            if pa[1] != pb[1]:\n", "            if pa[1] != pb[1] and False:\n"),
    # B2: `ne` read as `eq`
    'D3': ("rest = go(ins, i + 1, dict(env, **{x: z if pred == 'eq' else", "rest = go(ins, i + 1, dict(env, **{x: z if pred in ('eq', 'ne') else"),
    # B3: an integer phi takes its FIRST incoming value whatever the edge
    'D4': ("tok_ = inc[src]", "tok_ = list(inc.values())[0]"),
    # POST-PIN (RESULTS-T-DNRULES DR5): D4 reds A35 by a raise (the first edge's operand is unbound on the other edge), so A35's
    # value checks never ran under it. D4b: an integer phi's slot is NOT written by its edge (it passes its old value through).
    'D4b': ("vals.append(lop(tok_, phi_ty[n], env) if layer else val(operand(tok_, env)))", "vals.append(st['phi'][n])"),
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
