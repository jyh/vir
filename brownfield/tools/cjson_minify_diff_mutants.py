"""cjson_minify_diff_mutants.py (STATUS-vir row 888, PREDICTIONS-CJSON-DIFF): the comparator's own red. Two mutants of the
current T and the identity X0 are run through tools/cjson_minify_diff.py; prints each summary, its per-mode lines, and whether
the empty string differs in each mode.
  MT1: the DEFAULT handler's `ne` is `eq` (ICMP['ne'], used when layer is off).
  MT2: the LAYER handler's `ne` is `eq` (the `ex` line, used when layer is on).
cJSON_Minify's loop test `while (*json)` is `icmp ne i8 %3, 0`, so the empty string (region [0]) enters the loop under either
mutant, copies its 0, and reads the next cell, offset 1 of a 1-byte region: a fault where native prints OK 00.
usage (from brownfield/): python3 -I tools/cjson_minify_diff_mutants.py "$PWD" SCRATCH_DIR"""
import os
import subprocess
import sys

BF, OUT = sys.argv[1], sys.argv[2]
SRC = open(os.path.join(BF, 'tools', 'llvm2s1.py'), encoding='utf-8').read()
MUT = {
    'X0': ("def interp(prog, args, store, fuel=100000):", "def interp(prog, args, store, fuel=100000):"),
    'MT1': ("'ne': lambda a, b: ('prim', 'not', [('prim', 'eq', [a, b])])}", "'ne': lambda a, b: ('prim', 'eq', [a, b])}"),
    'MT2': ("ex = ('prim', 'not', [('var', xc)]) if pred == 'ne' else ('var', x)", "ex = ('var', xc) if pred == 'ne' else ('var', x)"),
}
rc = 0
for name, (old, new) in MUT.items():
    if SRC.count(old) != 1:
        print('%s: the mutation site occurs %d times, not once' % (name, SRC.count(old)))
        rc = 1
        continue
    path = os.path.join(OUT, 'T_%s.py' % name)
    with open(path, 'x', encoding='utf-8') as f:
        f.write(SRC.replace(old, new))
    p = subprocess.run([sys.executable, '-I', os.path.join(BF, 'tools', 'cjson_minify_diff.py'), path], capture_output=True,
                       text=True, cwd=BF)
    lines = p.stdout.strip().splitlines()
    print('%s rc=%d %s' % (name, p.returncode, lines[-1] if lines else p.stderr[-300:]))
    for l in lines:
        if l.startswith(('AGREE ', 'DIFFER D16', 'DIFFER C ', 'DIFFER H ')):
            print('   ' + l)
        elif l.strip().startswith('DIFFER -'):
            print('      empty string: ' + l.strip()[:160])
sys.exit(rc)
