"""row 910 (PREDICTIONS-T-VOIDNOT): compile vn.c to vn.O0.ll (probes/sudo/CMD.txt's O0 command), build vn_native under
ASan + signed-overflow UBSan (-O0, no recovery), run it on CASES, and write vn.native.txt (`vn HEX -> OK h`).
CASES: every string of length 0..4 over the bytes 'a' 'b' 'c' (121), the empty string included (HEX `-`).
usage (from anywhere): python3 -I run_native_vn.py BUILD_DIR   (the binary goes to BUILD_DIR, outside the tree)
Any outcome other than one clean `OK h` with h of the case's n = len + 1 bytes stops the run with rc 1."""
import itertools
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASES = [''.join(t) for k in range(5) for t in itertools.product('abc', repeat=k)]


def main():
    subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                    '-fdebug-prefix-map=%s=.' % HERE, '-o', 'vn.O0.ll', 'vn.c'], cwd=HERE, check=True)
    out = os.path.join(sys.argv[1], 'vn_native')
    subprocess.run(['clang', '-O0', '-g', '-fsanitize=address,signed-integer-overflow', '-fno-sanitize-recover=all',
                    '-fno-omit-frame-pointer', '-o', out, os.path.join(HERE, 'vn_native.c'), os.path.join(HERE, 'vn.c')], check=True)
    rows = []
    for c in CASES:
        hx = c.encode().hex()
        p = subprocess.run([out, hx], capture_output=True, text=True, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        n = len(c) + 1
        if (p.returncode != 0 or not re.fullmatch(r'OK [0-9a-f]{%d}\n' % (2 * n), p.stdout) or 'Sanitizer' in p.stderr
                or 'runtime error' in p.stderr):
            sys.exit('unclassified outcome for %r: rc %d, stdout %r, stderr %r' % (c, p.returncode, p.stdout, p.stderr[:300]))
        rows.append('vn %s -> %s' % (hx or '-', p.stdout.strip()))
    open(os.path.join(HERE, 'vn.native.txt'), 'w').write('\n'.join(rows) + '\n')
    print('wrote vn.O0.ll and vn.native.txt: %d rows' % len(rows))


if __name__ == '__main__':
    main()
