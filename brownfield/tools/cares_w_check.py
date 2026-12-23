#!/usr/bin/env python3
"""cares_w_check.py — STATUS-vir row 785: the W4-W6 deviations of object-CARES/cares_create_query_w.c (libc calls written as the
loops T reads, extract_cares_whole.py --w) MEASURED against the verbatim whole function cares_create_query_whole.c, natively.
usage: python3 -I tools/cares_w_check.py OUTDIR    (from brownfield/; OUTDIR must not exist; the binary and its run go there)

Both files are compiled into ONE binary (-O0 -g -fsanitize=address, each with its function renamed by -D), with a driver that
calls both on every name of tools/cares_native.py's population `names()` (loaded by path) x max_udp_size in {0, 1280} x rd in
{0, 1} (id 0x1234, class 1, type 1), and compares the return code, the length and every byte of the two buffers. Two planted
mutants of the W file must each be seen by its own route: one byte short in W4 (a fault under ASan) and a 1 in header byte 3
from W6 (a byte disagreement, no fault); a control that only ever faults would leave the byte comparison untested.
Exit 0 when the W build agrees on every case and both mutants are seen, 1 otherwise. Prints no absolute path.
LIMITS: native arm64 here, not x86-64; the population is cares_native's (names up to its LMAX over its alphabet, plus its
boundary names), not every C string; ASan sees a fault in either build, which is a disagreement by itself."""
import importlib.util
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.join(HERE, '..', 'object-CARES')
DRIVER = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int acq_v(const char *, int, int, unsigned short, int, unsigned char **, int *, int);
int acq_w(const char *, int, int, unsigned short, int, unsigned char **, int *, int);
int main(void) {
  char hex[4096]; char name[2048]; long cases = 0, bad = 0;
  while (fgets(hex, sizeof hex, stdin)) {
    size_t n = strlen(hex); while (n && (hex[n-1] == '\n' || hex[n-1] == '\r')) hex[--n] = 0;
    size_t k = 0; for (size_t i = 0; i + 1 < n; i += 2) { unsigned v; sscanf(hex + i, "%2x", &v); name[k++] = (char)v; }
    name[k] = 0;
    for (int udp = 0; udp <= 1280; udp += 1280) for (int rd = 0; rd <= 1; rd++) {
      unsigned char *bv = 0, *bw = 0; int lv = -7, lw = -7;
      int rv = acq_v(name, 1, 1, 0x1234, rd, &bv, &lv, udp);
      int rw = acq_w(name, 1, 1, 0x1234, rd, &bw, &lw, udp);
      cases++;
      int same = rv == rw && lv == lw && ((bv == 0) == (bw == 0)) && (bv == 0 || memcmp(bv, bw, (size_t)lv) == 0);
      if (!same) { bad++; if (bad <= 5) printf("DIFF name=%s udp=%d rd=%d: v rc=%d len=%d, w rc=%d len=%d\n", hex, udp, rd, rv, lv, rw, lw); }
      free(bv); free(bw);
    }
  }
  printf("cases=%ld disagreements=%ld\n", cases, bad);
  return bad ? 1 : 0;
}
'''


def load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def main(argv):
    out = argv[1]
    os.makedirs(out)   # refuses an existing OUTDIR
    sys.path.insert(0, HERE)
    cn = load('cares_native', 'cares_native.py')
    pop = cn.names()
    hexes = ''.join(bytes(b & 0xff for b in nm).hex() + '\n' for nm in pop)
    # each file gets its own -D, so they are compiled apart, then linked with the driver
    objs = []
    for tag, src in (('v', os.path.join(OBJ, 'cares_create_query_whole.c')), ('w', os.path.join(OBJ, 'cares_create_query_w.c'))):
        o = os.path.join(out, tag + '.o')
        r = subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-c', '-o', o, '-Dares_create_query=acq_' + tag, src],
                           capture_output=True, text=True)
        if r.returncode:
            sys.exit('compile %s rc %d: %s' % (tag, r.returncode, r.stderr[-400:]))
        objs.append(o)
    w_text = open(os.path.join(OBJ, 'cares_create_query_w.c'), encoding='utf-8').read()
    # two planted mutants of the W file: MUT-SHORT (W4 counts one byte short: the buffer is too small, a FAULT under ASan) and
    # MUT-BYTE (W6 writes 1 into header byte 3: a byte DISAGREEMENT with no fault). Each must be detected, by its own route.
    muts = {'mut-short': ('  for (len = 0; name[len]; len++)   /* W4: strlen(name) */\n',
                          '  for (len = 0; name[len] && name[len + 1]; len++)   /* MUTANT: one byte short */\n'),
            'mut-byte': ('  for (size_t w6 = 0; w6 < HFIXEDSZ; w6++)   /* W6: memset(q, 0, HFIXEDSZ) */\n    q[w6] = 0;\n',
                         '  for (size_t w6 = 0; w6 < HFIXEDSZ; w6++)   /* W6: memset(q, 0, HFIXEDSZ) */\n'
                         '    q[w6] = (w6 == 3);   /* MUTANT */\n')}
    mobjs = {}
    for tag, (old, new) in muts.items():
        if w_text.count(old) != 1:
            sys.exit('REFUSED: the %s anchor read %d times' % (tag, w_text.count(old)))
        ms = os.path.join(out, tag + '.c')
        with open(ms, 'w', encoding='utf-8') as f:
            f.write(w_text.replace(old, new))
        om = os.path.join(out, tag + '.o')
        r = subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-c', '-o', om, '-Dares_create_query=acq_w', ms],
                           capture_output=True, text=True)
        if r.returncode:
            sys.exit('compile %s rc %d: %s' % (tag, r.returncode, r.stderr[-400:]))
        mobjs[tag] = om
    drv = os.path.join(out, 'driver.c')
    with open(drv, 'w', encoding='utf-8') as f:
        f.write(DRIVER)
    res = {}
    for tag, wo in [('w', objs[1])] + list(mobjs.items()):
        exe = os.path.join(out, 'wcheck_' + tag)
        r = subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-o', exe, drv, objs[0], wo], capture_output=True, text=True)
        if r.returncode:
            sys.exit('link %s rc %d: %s' % (tag, r.returncode, r.stderr[-400:]))
        p = subprocess.run([exe], input=hexes, capture_output=True, text=True)
        last = [ln for ln in p.stdout.splitlines() if ln.startswith('cases=')]
        res[tag] = (p.returncode, last[-1] if last else 'NO SUMMARY', [ln for ln in p.stdout.splitlines() if ln.startswith('DIFF')][:3],
                    'AddressSanitizer' in p.stderr)
        print(f'{tag}: rc={p.returncode} {res[tag][1]} asan={res[tag][3]}')
        for ln in res[tag][2]:
            print('   ', ln)
    short_seen = res['mut-short'][0] != 0 and res['mut-short'][3]                      # its route: an ASan fault
    byte_seen = (res['mut-byte'][0] == 1 and not res['mut-byte'][3]                     # its route: a disagreement, no fault
                 and res['mut-byte'][1].startswith('cases=') and not res['mut-byte'][1].endswith('disagreements=0'))
    ok = res['w'][0] == 0 and res['w'][1].endswith('disagreements=0') and not res['w'][3] and short_seen and byte_seen
    print(f'VERDICT: names={len(pop)}; W4-W6 against the verbatim function: {res["w"][1]}, asan={res["w"][3]}; '
          f'mut-short seen by a fault: {short_seen}; mut-byte seen by a disagreement: {byte_seen} ({res["mut-byte"][1]}) '
          f'-> {"HOLDS" if ok else "FAILS"}')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
