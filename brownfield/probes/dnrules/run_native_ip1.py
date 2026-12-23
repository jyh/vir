"""row 836 POST-PIN (RESULTS-T-DNRULES, DR4): build dnrules_native.c (unchanged) with or1.c, pe.c and ip1.c in place of ip.c, under
the same sanitizers as run_native.py, run it on cases.txt's `ip` rows, and write ip1.native.txt (`ip1 S T -> RET r`).

usage: python3 -I run_native_ip1.py BUILD_DIR   (the binary goes to BUILD_DIR, outside the tree)
Any outcome other than one clean `RET r` stops the run with rc 1, as run_native.py does.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    out = os.path.join(sys.argv[1], 'dnrules_native_ip1')
    subprocess.run(['clang', '-O0', '-g', '-fsanitize=address,signed-integer-overflow', '-fno-sanitize-recover=all',
                    '-fno-omit-frame-pointer', '-o', out] + [os.path.join(HERE, f) for f in
                                                              ('dnrules_native.c', 'or1.c', 'pe.c', 'ip1.c')], check=True)
    rows = []
    for line in open(os.path.join(HERE, 'cases.txt')):
        f = line.split()
        if not f or line.startswith('#') or f[0] != 'ip':
            continue
        p = subprocess.run([out] + f, capture_output=True, text=True, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        if p.returncode != 0 or not re.fullmatch(r'RET -?\d+\n', p.stdout) or 'Sanitizer' in p.stderr or 'runtime error' in p.stderr:
            sys.exit('unclassified outcome for %r: rc %d, stdout %r, stderr %r' % (f, p.returncode, p.stdout, p.stderr[:300]))
        rows.append(' '.join(['ip1'] + f[1:]) + ' -> ' + p.stdout.strip())
    open(os.path.join(HERE, 'ip1.native.txt'), 'w').write('\n'.join(rows) + '\n')
    print('wrote ip1.native.txt: %d rows' % len(rows))


if __name__ == '__main__':
    main()
