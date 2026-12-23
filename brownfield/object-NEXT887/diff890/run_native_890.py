"""STATUS-vir row 890: build musl inet_pton under ASan twice, the object of record (v1.1.7, obj/musl_inet_pton_v117.c, musl's
verbatim file) and the stand-in S6 (obj/musl_inet_pton_v117__S6.c, row 887's S1..S6), each linked with drive_inet_hex.c; run
each on every case of cases_890.py in each of the three heap LAYOUTS (two, sa, as: drive_inet_hex.c's header), and write the
table inet.native.txt.

usage: python3 -I run_native_890.py BUILD_DIR OUT_TABLE   (the binaries go to BUILD_DIR, outside the tree: they carry build paths)
Each table line is `<af> <hex|-> -> <outcome>`:
  `OK <ret> <hex of a0>`;
  `ASAN:stack-buffer-overflow <READ|WRITE> at <o> of a <N>-byte '<var>'` (o = the access offset minus the variable's start,
    from the frame description "[start, end) 'var' ... <== Memory access at offset X");
  `ASAN:<kind> <READ|WRITE> at <o> of a <n>-byte region` (a heap block: o = N + K from "located K bytes after N-byte region");
  `HANG` (alive past the bound, re-driven ALONE with a 30 s bound and kept only if it times out again: row 888's ADDENDUM 1).
Any OTHER outcome, any case where the two builds differ, or any case whose outcome differs between the three layouts, prints
a line and makes the run rc 1; the table is written only when every case has ONE outcome across 2 builds x 3 layouts.
ASan runs with symbolize=0 (row 888's ADDENDUM 1); the frame description needs no symbolizer (checked on S6's bug case).
"""
import concurrent.futures
import importlib.util
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.join(HERE, '..', 'obj')
spec = importlib.util.spec_from_file_location('cases_890', os.path.join(HERE, 'cases_890.py'))
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
BUILDS = {'v117': 'musl_inet_pton_v117.c', 'S6': 'musl_inet_pton_v117__S6.c'}
LAYOUTS = ('two', 'sa', 'as')


def outcome(binary, af, s, layout, bound=10):
    try:
        p = subprocess.run([binary, str(af), C.hexof(s), layout, str(C.a0len(af))], capture_output=True, text=True,
                           timeout=bound, env=dict(os.environ, ASAN_OPTIONS='abort_on_error=0:detect_leaks=0:symbolize=0'))
    except subprocess.TimeoutExpired:
        return 'HANG'
    if p.returncode == 0 and re.fullmatch(r'OK -?\d+ [0-9a-f]*\n', p.stdout):
        return p.stdout.strip()
    m = re.search(r'ERROR: AddressSanitizer: (\S+)', p.stderr)
    k = re.search(r'^(READ|WRITE) of size \d+ at', p.stderr, re.M)
    st = re.search(r"\[(\d+), (\d+)\) '(\w+)'[^\n]*<== Memory access at offset (\d+)", p.stderr)
    hp = re.search(r'is located (\d+) bytes after (\d+)-byte region', p.stderr)
    if m and k and st:
        a, b, var, x = int(st.group(1)), int(st.group(2)), st.group(3), int(st.group(4))
        return "ASAN:%s %s at %d of a %d-byte '%s'" % (m.group(1), k.group(1), x - a, b - a, var)
    if m and k and hp:
        return 'ASAN:%s %s at %d of a %d-byte region' % (m.group(1), k.group(1), int(hp.group(2)) + int(hp.group(1)),
                                                        int(hp.group(2)))
    return 'OTHER rc=%d %s' % (p.returncode, (p.stdout + p.stderr).strip().splitlines()[:1])


def main(argv):
    bd, out = argv[0], argv[1]
    bins = {}
    for v, src in BUILDS.items():
        bins[v] = os.path.join(bd, 'inet890_' + v)
        r = subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer', '-o', bins[v],
                            os.path.join(HERE, 'drive_inet_hex.c'), os.path.join(OBJ, src)], capture_output=True, text=True)
        print('build %s rc=%d%s' % (v, r.returncode, (' ' + r.stderr.strip()[:200]) if r.returncode else ''))
        if r.returncode:
            return 1
    cs = list(C.cases())
    jobs = [(v, lay) for v in BUILDS for lay in LAYOUTS]
    res = {}
    with concurrent.futures.ThreadPoolExecutor(8) as ex:
        for v, lay in jobs:
            res[(v, lay)] = list(ex.map(lambda c, v=v, lay=lay: outcome(bins[v], c[0], c[1], lay), cs))
    redriven = still = 0
    for key in jobs:
        for i, (af, s) in enumerate(cs):
            if res[key][i] == 'HANG':
                redriven += 1
                res[key][i] = outcome(bins[key[0]], af, s, key[1], bound=30)
                still += res[key][i] == 'HANG'
    print('HANG re-driven alone (30 s bound): %d, still HANG: %d' % (redriven, still))
    bad = 0
    tally = {}
    for i, (af, s) in enumerate(cs):
        got = {key: res[key][i] for key in jobs}
        if len(set(got.values())) != 1:
            bad += 1
            if bad <= 20:
                print('DIFFER %d %s | %s' % (af, C.hexof(s), ' | '.join('%s/%s %s' % (k[0], k[1], g) for k, g in got.items())))
            continue
        o = got[jobs[0]]
        if o.startswith('OTHER'):
            bad += 1
            print('OTHER %d %s | %s' % (af, C.hexof(s), o))
        key = '%s af=%d' % (o.split(' at ')[0] + (' at ' + o.split(' at ')[1] if o.startswith('ASAN') else '')
                            if o.startswith('ASAN') else ' '.join(o.split()[:2]), af)
        tally[key] = tally.get(key, 0) + 1
    print('run_native_890: cases %d (cases_890.size() %d) x builds %d x layouts %d; cases with more than one outcome or OTHER: %d'
          % (len(cs), C.size(), len(BUILDS), len(LAYOUTS), bad))
    for k in sorted(tally):
        print('  %-64s %d' % (k, tally[k]))
    if bad:
        return 1
    with open(out, 'x', encoding='utf-8') as f:
        for i, (af, s) in enumerate(cs):
            f.write('%d %s -> %s\n' % (af, C.hexof(s), res[('S6', 'two')][i]))
    print('table written: %d lines' % len(cs))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
