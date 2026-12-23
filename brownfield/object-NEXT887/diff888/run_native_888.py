"""STATUS-vir row 888: build cJSON_Minify under ASan twice, the object of record (v1.7.10, void) and the stand-in S2 (int, `!`
written as `== 0`), run each on every case of cases_888.py, and write cjson.native.txt.

usage: python3 -I run_native_888.py BUILD_DIR OUT_TABLE   (the binaries go to BUILD_DIR, outside the tree: they carry build paths)
Each line is `<hex|-> -> <outcome>`: `OK <hex of all n bytes>`, or `ASAN:<kind> <READ|WRITE> at <offset> of a <n>-byte region`
(offset = ASan's "located K bytes after N-byte region", N + K), or `HANG` (alive after 3 s, killed). Any other outcome, or any
case where the two builds differ, prints DIFFER-BUILD or OTHER and makes the run rc 1; the table is written only when the two
builds agree on every case (it then holds that one outcome). Runs 8 cases at a time.
ADDENDUM 1 (after the first run, RESULTS-CJSON-DIFF): that run read HANG on 8 consecutive v1710 cases (the pool's width) which,
re-driven alone, each fault at offset n in 0.13 s, as S2 and the model read them: a box-level stall, not a hang. So a HANG is now
re-driven ALONE with a 30 s bound and kept only if it times out again (the count of re-drives is printed), and ASan runs with
symbolize=0 (no symbolizer process per fault; the READ/WRITE line and the "located K bytes after N-byte region" line need none).
"""
import concurrent.futures
import importlib.util
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.join(HERE, '..', 'obj')
NAT = os.path.join(HERE, '..', 'native')
spec = importlib.util.spec_from_file_location('cases_888', os.path.join(HERE, 'cases_888.py'))
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
BUILDS = {'v1710': ('cjson_minify_v1710.c', 'void'), 'S2': ('cjson_minify_v1710__S2.c', 'int')}


def outcome(binary, b, bound=3):
    try:
        p = subprocess.run([binary, C.hexof(b)], capture_output=True, text=True, timeout=bound,
                           env=dict(os.environ, ASAN_OPTIONS='abort_on_error=0:detect_leaks=0:symbolize=0'))
    except subprocess.TimeoutExpired:
        return 'HANG'
    if p.returncode == 0 and re.fullmatch(r'OK [0-9a-f]+\n', p.stdout):
        return p.stdout.strip()
    m = re.search(r'ERROR: AddressSanitizer: (\S+)', p.stderr)
    k = re.search(r'^(READ|WRITE) of size 1 at', p.stderr, re.M)
    a = re.search(r'is located (\d+) bytes after (\d+)-byte region', p.stderr)
    if m and k and a:
        return 'ASAN:%s %s at %d of a %d-byte region' % (m.group(1), k.group(1), int(a.group(2)) + int(a.group(1)), int(a.group(2)))
    return 'OTHER rc=%d %s' % (p.returncode, (p.stdout + p.stderr).strip().splitlines()[:1])


def main(argv):
    bd, out = argv[0], argv[1]
    bins = {}
    for v, (src, ret) in BUILDS.items():
        bins[v] = os.path.join(bd, 'minify888_' + v)
        r = subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer', '-DRET=' + ret, '-o', bins[v],
                            os.path.join(NAT, 'drive_minify_hex.c'), os.path.join(OBJ, src)], capture_output=True, text=True)
        print('build %s rc=%d%s' % (v, r.returncode, (' ' + r.stderr.strip()[:200]) if r.returncode else ''))
        if r.returncode:
            return 1
    cs = list(C.cases())
    res = {}
    with concurrent.futures.ThreadPoolExecutor(8) as ex:
        for v in BUILDS:
            res[v] = list(ex.map(lambda b, v=v: outcome(bins[v], b), cs))
    redriven = still = 0
    for v in BUILDS:
        for i, b in enumerate(cs):
            if res[v][i] == 'HANG':
                redriven += 1
                res[v][i] = outcome(bins[v], b, bound=30)
                still += res[v][i] == 'HANG'
    print('HANG re-driven alone (30 s bound): %d, still HANG: %d' % (redriven, still))
    bad = 0
    tally = {}
    for i, b in enumerate(cs):
        a, s = res['v1710'][i], res['S2'][i]
        if a != s:
            bad += 1
            print('DIFFER-BUILD %s | v1710 %s | S2 %s' % (C.hexof(b), a, s))
        elif a.startswith('OTHER'):
            bad += 1
            print('OTHER %s | %s' % (C.hexof(b), a))
        key = a.split(' at ')[0] if a.startswith('ASAN') else a.split()[0]
        if a.startswith('ASAN'):
            key += ' offset=n+%d' % (int(a.split(' at ')[1].split()[0]) - (len(b) + 1))
        tally[key] = tally.get(key, 0) + 1
    print('run_native_888: cases %d (cases_888.size() %d), builds differ on %d' % (len(cs), C.size(), bad))
    for k in sorted(tally):
        print('  %-48s %d' % (k, tally[k]))
    if bad:
        return 1
    with open(out, 'x', encoding='utf-8') as f:
        for i, b in enumerate(cs):
            f.write('%s -> %s\n' % (C.hexof(b), res['S2'][i]))
    print('table written: %d lines' % len(cs))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
