"""t_liveload_mutants.py (row 837, PREDICTIONS-T-LIVELOAD LL3): apply each mutant (L0 the identity control) to a copy of T in a
symlinked mirror (every object* dir and probes/), run its selftest, report the failing arms. t_retheap_mutants.py's form.
usage (from brownfield/): python3 -I tools/t_liveload_mutants.py "$PWD" SCRATCH_DIR   (SCRATCH_DIR outside the tree)
Each mutant's old text must occur exactly once in T, or the run stops (a mutant that edits nothing is no mutant)."""
import os, re, subprocess, sys, shutil

BF, OUT = sys.argv[1], sys.argv[2]
SRC = open(os.path.join(BF, 'tools', 'llvm2s1.py')).read()
MUT = {
    'L0': ("def tdisp(st, t, o, nm):", "def tdisp(st, t, o, nm):"),   # the control: the mirror itself must be green
    # B4: the path check dropped (every slot load binds, a store between or not)
    'L1': ("% (x_, slot_, X_, lab, slot_, hit_[0])) if hit_ else None", "% (x_, slot_, X_, lab, slot_, hit_[0])) if hit_ and False else None"),
    # B4: the binding is the slot's zero placeholder, not the entry state's value
    'L2': ("v_ = st['slot'][slot_]", "v_ = zero_of(slot_)"),
    # B4: the defining block not excluded (paths that re-run the load count)
    'L3': ("if y_ in seen_ or y_ == avoid:", "if y_ in seen_:"),
    # POST-PIN (RESULTS-T-LIVELOAD LL6): the pinned control L2 touches only the INT branch, and musl's live value is a POINTER.
    # L4: a ptr slot's live binding at offset 0 (its moving offset dropped); invisible on musl v1.1.2, whose dest is at 0 there.
    'L4': ("o_ = st['off'][slot_] if slot_ in moving else ('int', 0)", "o_ = ('int', 0)"),
    # L5: a ptr slot's live binding one cell past its offset; must show on musl v1.1.2 (dend one cell long: the clamp moves)
    'L5': ("env[x_] = ('ptr', pslot_region[slot_], o_)", "env[x_] = ('ptr', pslot_region[slot_], ('prim', 'add', [o_, ('int', 1)]))"),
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
