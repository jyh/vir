"""run_asan_sudo.py — PREDICTIONS-SUDO-INTAKE SI4: each narrowed sudo file natively under AddressSanitizer, on W0-W3.

usage: python3 -I tools/run_asan_sudo.py <object-SUDO dir> <outdir>
Builds <outdir>/<f> from main_sudo.c and <f>.c (clang -fsanitize=address -O0 -g), runs each witness in its own process, keeps
each run's stdout and stderr in <outdir>/<f>.<W>.out and .err, and prints one line per run:
  <f> <W> rc=<rc> <outcome>
where the outcome is CLASSIFIED FROM THE RUN'S OWN BYTES, never typed:
  READ|WRITE <size> <region>+<k>   ASan's first report (its `READ of size N at ADDR` line); the region is whichever of the
                                   harness's RANGES (from, user_args) holds ADDR within [start, start + len], k = ADDR - start
  RESULT <...>                     the harness's result line (NULL, or user_args's bytes in hex up to its first NUL)
  UNCLASSIFIED                     anything else (a build failure, no RESULT and no report, an address in neither region)
Exits 1 if any run is UNCLASSIFIED or any build fails, else 0.
"""
import pathlib
import re
import subprocess
import sys

FILES = ('unescape_one', 'unescape_one_fixed', 'unescape_one_m1', 'unescape_one_m2')
WITNESSES = ('W0', 'W1', 'W2', 'W3')


def classify(out, err):
    rm = re.search(r'^RANGES from=(0x[0-9a-f]+)\+(\d+) user_args=(0x[0-9a-f]+)\+(\d+)$', err, re.M)
    am = re.search(r'^(READ|WRITE) of size (\d+) at (0x[0-9a-f]+)', err, re.M)
    if am:
        if not rm:
            return 'UNCLASSIFIED (a report with no RANGES line)'
        addr = int(am.group(3), 16)
        for name, start, n in (('from', rm.group(1), rm.group(2)), ('user_args', rm.group(3), rm.group(4))):
            k = addr - int(start, 16)
            if 0 <= k <= int(n):
                return '%s %s %s+%d' % (am.group(1), am.group(2), name, k)
        return 'UNCLASSIFIED (address %s in neither region)' % am.group(3)
    res = re.search(r'^RESULT( .*)?$', out, re.M)
    if res and 'ERROR: AddressSanitizer' not in err:
        return res.group(0)
    return 'UNCLASSIFIED (no RESULT and no report)'


def main():
    obj, outdir = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    outdir.mkdir(parents=True, exist_ok=True)
    bad = 0
    for f in FILES:
        exe = outdir / f
        b = subprocess.run(['clang', '-fsanitize=address', '-O0', '-g', '-o', str(exe),
                            str(obj / 'main_sudo.c'), str(obj / (f + '.c'))], capture_output=True, text=True)
        if b.returncode != 0:
            print('%s BUILD rc=%d %s' % (f, b.returncode, b.stderr.strip().splitlines()[:1]))
            bad += 1
            continue
        for w in WITNESSES:
            r = subprocess.run([str(exe), w], capture_output=True, text=True)
            (outdir / ('%s.%s.out' % (f, w))).write_text(r.stdout)
            (outdir / ('%s.%s.err' % (f, w))).write_text(r.stderr)
            c = classify(r.stdout, r.stderr)
            bad += c.startswith('UNCLASSIFIED')
            print('%s %s rc=%d %s' % (f, w, r.returncode, c))
    print('run_asan_sudo: %d runs, %d unclassified or unbuilt' % (len(FILES) * len(WITNESSES), bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
