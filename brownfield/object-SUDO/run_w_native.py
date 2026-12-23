"""row 818 (PREDICTIONS-SUDO-W-DIFF): build w_native under ASan with both W twins and run it on every row of w_cases.txt; write
w.native.txt.

usage: python3 -I run_w_native.py BUILD_DIR   (run from object-SUDO/; the binary goes to BUILD_DIR, outside the tree)
Each output line is the case's four fields, `->`, and the outcome: the binary's one line (NULL or STR …), `ASAN:<kind> <READ|WRITE>
at <offset> of a <M>-byte region` from ASan's report (offset = ASan's "located N bytes after M-byte region", M + N), or `T-ONLY`
for a tag past 2 (not run). Any other outcome stops the run with rc 1.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    out = os.path.join(sys.argv[1], 'w_native')
    subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer', '-o', out] +
                   [os.path.join(HERE, f) for f in ('w_native.c', 'unescape_w.c', 'unescape_fixed_w.c')], check=True)
    rows = []
    for line in open(os.path.join(HERE, 'w_cases.txt')):
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split()
        if len(f) != 4:
            sys.exit('bad row: %r' % line)
        if any(int(t) > 2 for t in f[3].split(',')):
            rows.append(' '.join(f) + ' -> T-ONLY')
            continue
        p = subprocess.run([out] + f, capture_output=True, text=True, env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0'))
        m = re.search(r'ERROR: AddressSanitizer: ([\w-]+)', p.stderr)
        rw = re.search(r'\b(READ|WRITE) of size', p.stderr)
        at = re.search(r'is located (\d+) bytes after (\d+)-byte region', p.stderr)   # the fault's offset into its block
        if p.returncode == 0 and re.fullmatch(r'(NULL|STR [0-9a-f]{2}(,[0-9a-f]{2})*)\n', p.stdout) and not m:
            rows.append(' '.join(f) + ' -> ' + p.stdout.strip())
        elif p.returncode != 0 and m:
            rows.append(' '.join(f) + ' -> ASAN:' + m.group(1) + (' ' + rw.group(1) if rw else '') +
                        (' at %d of a %s-byte region' % (int(at.group(1)) + int(at.group(2)), at.group(2)) if at else ''))
        else:
            sys.exit('unclassified outcome for %r: rc %d, stdout %r, stderr %r' % (f, p.returncode, p.stdout, p.stderr[:300]))
    open(os.path.join(HERE, 'w.native.txt'), 'w').write('\n'.join(rows) + '\n')
    print('wrote w.native.txt: %d rows' % len(rows))


if __name__ == '__main__':
    main()
