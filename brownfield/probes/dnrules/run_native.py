"""row 836 (PREDICTIONS-T-DNRULES): build dnrules_native with or1.c, pe.c and ip.c under ASan + signed-overflow UBSan (-O0, no
recovery) and run it on every row of cases.txt; write dnrules.native.txt.

usage: python3 -I run_native.py BUILD_DIR   (the binary goes to BUILD_DIR, outside the tree)
Each output line is the case's fields, `->`, and the binary's one printed line (`RET r`). Any other outcome (a nonzero rc, a
sanitizer report, an unparsable stdout) stops the run with rc 1, so the table holds only outcomes the binary produced.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    out = os.path.join(sys.argv[1], 'dnrules_native')
    subprocess.run(['clang', '-O0', '-g', '-fsanitize=address,signed-integer-overflow', '-fno-sanitize-recover=all',
                    '-fno-omit-frame-pointer', '-o', out] + [os.path.join(HERE, f) for f in
                                                              ('dnrules_native.c', 'or1.c', 'pe.c', 'ip.c')], check=True)
    rows = []
    for line in open(os.path.join(HERE, 'cases.txt')):
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split()
        p = subprocess.run([out] + f, capture_output=True, text=True, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        if p.returncode != 0 or not re.fullmatch(r'RET -?\d+\n', p.stdout) or 'Sanitizer' in p.stderr or 'runtime error' in p.stderr:
            sys.exit('unclassified outcome for %r: rc %d, stdout %r, stderr %r' % (f, p.returncode, p.stdout, p.stderr[:300]))
        rows.append(' '.join(f) + ' -> ' + p.stdout.strip())
    open(os.path.join(HERE, 'dnrules.native.txt'), 'w').write('\n'.join(rows) + '\n')
    print('wrote dnrules.native.txt: %d rows' % len(rows))


if __name__ == '__main__':
    main()
