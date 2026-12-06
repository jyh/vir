"""sudo_w_diff_mutants.py (row 818, PREDICTIONS-SUDO-W-DIFF): the comparator's own red. Two mutants of the current T (M1: the
dispatch's else reads (s1, o); M2: tag j reads s_(K+1-j)) and the identity X0 are run through tools/sudo_w_diff.py; prints each
summary and its first DIFFER lines. usage (from brownfield/): python3 -I tools/sudo_w_diff_mutants.py "$PWD" SCRATCH_DIR"""
import os, subprocess, sys
BF, OUT = sys.argv[1], sys.argv[2]
SRC = open(os.path.join(BF, 'tools', 'llvm2s1.py')).read()
MUT = {
    'X0': ("def tdisp(st, t, o, nm):", "def tdisp(st, t, o, nm):"),
    'M1': ("[st['cap']['s1'], ('int', -1)], nm + '_f'", "[st['cap']['s1'], o], nm + '_f'"),
    'M2': ("[st['cap']['s%d' % j], o], '%s_%d'", "[st['cap']['s%d' % (K + 1 - j)], o], '%s_%d'"),
}
for name, (old, new) in MUT.items():
    assert SRC.count(old) == 1, name
    path = os.path.join(OUT, 'T_%s.py' % name)
    open(path, 'w').write(SRC.replace(old, new))
    p = subprocess.run([sys.executable, '-I', os.path.join(BF, 'tools', 'sudo_w_diff.py'), path], capture_output=True, text=True, cwd=BF)
    diffs = [l for l in p.stdout.splitlines() if l.startswith('DIFFER')]
    print('%s rc=%d %s' % (name, p.returncode, p.stdout.strip().splitlines()[-1] if p.stdout.strip() else p.stderr[-300:]))
    for l in diffs[:3]:
        print('   ', l[:170])
