"""row 837 POST-PIN (RESULTS-T-LIVELOAD LL6): compile lp.c to lp.O0.ll (probes/sudo/CMD.txt's O0 command), build lp_native under
ASan + signed-overflow UBSan (-O0, no recovery), run it on CASES, and write lp.native.txt (`lp HEX S -> RET r`).
usage (from anywhere): python3 -I run_native_lp.py BUILD_DIR   (the binary goes to BUILD_DIR, outside the tree)
Any outcome other than one clean `RET r` stops the run with rc 1."""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASES = [('0a,0b,0c,0d', s) for s in (-1, 0, 1, 2, 3, 100)] + [('ff,80,01,7f', s) for s in (-1, 0, 2)]


def main():
    subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                    '-fdebug-prefix-map=%s=.' % HERE, '-o', 'lp.O0.ll', 'lp.c'], cwd=HERE, check=True)
    out = os.path.join(sys.argv[1], 'lp_native')
    subprocess.run(['clang', '-O0', '-g', '-fsanitize=address,signed-integer-overflow', '-fno-sanitize-recover=all',
                    '-fno-omit-frame-pointer', '-o', out, os.path.join(HERE, 'lp_native.c'), os.path.join(HERE, 'lp.c')], check=True)
    rows = []
    for hx, s in CASES:
        p = subprocess.run([out, hx, str(s)], capture_output=True, text=True, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        if p.returncode != 0 or not re.fullmatch(r'RET -?\d+\n', p.stdout) or 'Sanitizer' in p.stderr or 'runtime error' in p.stderr:
            sys.exit('unclassified outcome for %r: rc %d, stdout %r, stderr %r' % ((hx, s), p.returncode, p.stdout, p.stderr[:300]))
        rows.append('lp %s %d -> %s' % (hx, s, p.stdout.strip()))
    open(os.path.join(HERE, 'lp.native.txt'), 'w').write('\n'.join(rows) + '\n')
    print('wrote lp.O0.ll and lp.native.txt: %d rows' % len(rows))


if __name__ == '__main__':
    main()
