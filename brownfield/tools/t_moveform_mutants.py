"""t_moveform_mutants.py (STATUS-vir row 737, PREDICTIONS-T-MOVEFORM MF5): the backwards reds. Three one-site mutants of T, each
disabling the --movechk-formed probe at ONE escape (the call `fprobe(` replaced by an identity on its last argument, the rest),
each written into its own scratch MIRROR (tools/llvm2s1.py the mutant; object*, probes symlinked to this tree), and each mirror's
selftest run. Prints each mutant's selftest summary and the fixtures its FAIL lines name.
usage: python3 -I tools/t_moveform_mutants.py SCRATCH_DIR   (SCRATCH_DIR must not exist; it is created)"""
import os
import re
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
scratch = sys.argv[1]
os.makedirs(scratch)          # refuses an existing directory
src = open(os.path.join(here, 'llvm2s1.py')).read()
SITES = [('ptrtoint', 'return fprobe(pm.group(2), pv, i, lab, st,'),
         ('icmp-null', 'return fprobe(cm.group(3), operand('),
         ('ret', 'out = fprobe(m.group(2)[1:], pv, i, lab, st, out)')]
for site, anchor in SITES:
    assert src.count(anchor) == 1, (site, src.count(anchor))
    mut = src.replace(anchor, anchor.replace('fprobe(', '(lambda *a_: a_[-1])(', 1))
    d = os.path.join(scratch, site)
    os.makedirs(os.path.join(d, 'tools'))
    open(os.path.join(d, 'tools', 'llvm2s1.py'), 'x').write(mut)
    for e in os.listdir(root):
        if e.startswith('object') or e == 'probes':
            os.symlink(os.path.join(root, e), os.path.join(d, e))
    p = subprocess.run([sys.executable, '-I', os.path.join(d, 'tools', 'llvm2s1.py'), '--selftest'],
                       capture_output=True, text=True)
    lines = p.stdout.splitlines()
    fails = [l for l in lines if l.strip().startswith('FAIL')]
    named = sorted({m for l in fails for m in re.findall(r'\bmc_f\w+', l)})
    arms = sorted({re.match(r'\s*FAIL (A\d+\w*)', l).group(1) for l in fails if re.match(r'\s*FAIL (A\d+\w*)', l)})
    print('%-10s rc=%d %s | FAIL lines %d | arms %s | fixtures named %s'
          % (site, p.returncode, lines[0] if lines else '(no output)', len(fails), arms, named))
