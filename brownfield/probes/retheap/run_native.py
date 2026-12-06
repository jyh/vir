"""row 817 (PREDICTIONS-T-RETHEAP): build rh_native under ASan and run it on every row of cases.txt; write rh.native.txt.

usage: python3 -I run_native.py BUILD_DIR   (run from probes/retheap/; the binary goes to BUILD_DIR, outside the tree)
Each output line is the case's two fields, `->`, and the binary's one printed line (NULL, BYTE v, END). Any other outcome (a
nonzero rc, an ASan report, an unparsable stdout) stops the run with rc 1, so the table holds only outcomes the binary produced.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    out = os.path.join(sys.argv[1], 'rh_native')
    subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer', '-o', out,
                    os.path.join(HERE, 'rh_native.c'), os.path.join(HERE, 'rh.c')], check=True)
    rows = []
    for line in open(os.path.join(HERE, 'cases.txt')):
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split()
        if len(f) != 2:
            sys.exit('bad row: %r' % line)
        p = subprocess.run([out] + f, capture_output=True, text=True, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        if p.returncode != 0 or not re.fullmatch(r'(NULL|END|BYTE \d+)\n', p.stdout) or 'AddressSanitizer' in p.stderr:
            sys.exit('unclassified outcome for %r: rc %d, stdout %r, stderr %r' % (f, p.returncode, p.stdout, p.stderr[:300]))
        rows.append(' '.join(f) + ' -> ' + p.stdout.strip())
    open(os.path.join(HERE, 'rh.native.txt'), 'w').write('\n'.join(rows) + '\n')
    print('wrote rh.native.txt: %d rows' % len(rows))


if __name__ == '__main__':
    main()
