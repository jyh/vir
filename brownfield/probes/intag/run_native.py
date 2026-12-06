"""row 816 (PREDICTIONS-T-INTAG): build it_native under ASan and run it on every row of cases.txt; write it.native.txt.

usage: python3 -I run_native.py BUILD_DIR   (run from probes/intag/; the binary goes to BUILD_DIR, outside the tree)
Each output line is the case's five fields, `->`, and the outcome: the printed integer, `ASAN:<kind>` from ASan's ERROR line,
or `T-ONLY` for a tag past 2 (not run: native has no third string). Any other outcome (a nonzero rc with no ASan line, an
unparsable stdout) stops the run with rc 1, so the table holds only outcomes the binary produced.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    out = os.path.join(sys.argv[1], 'it_native')
    cmd = ['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer', '-o', out] + \
        [os.path.join(HERE, f) for f in ('it_native.c', 'it_walk.c', 'it_index.c')]
    subprocess.run(cmd, check=True)
    rows = []
    for line in open(os.path.join(HERE, 'cases.txt')):
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split()
        if len(f) != 5:
            sys.exit('bad row: %r' % line)
        if any(int(t) > 2 for t in f[4].split(',')):
            rows.append(' '.join(f) + ' -> T-ONLY')
            continue
        p = subprocess.run([out] + f, capture_output=True, text=True, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        m = re.search(r'ERROR: AddressSanitizer: ([\w-]+)', p.stderr)
        if p.returncode == 0 and re.fullmatch(r'-?\d+\n', p.stdout) and not m:
            rows.append(' '.join(f) + ' -> ' + p.stdout.strip())
        elif p.returncode != 0 and m:
            rows.append(' '.join(f) + ' -> ASAN:' + m.group(1))
        else:
            sys.exit('unclassified outcome for %r: rc %d, stdout %r, stderr %r' % (f, p.returncode, p.stdout, p.stderr[:300]))
    open(os.path.join(HERE, 'it.native.txt'), 'w').write('\n'.join(rows) + '\n')
    print('wrote it.native.txt: %d rows' % len(rows))


if __name__ == '__main__':
    main()
