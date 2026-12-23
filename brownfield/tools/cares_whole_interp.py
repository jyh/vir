#!/usr/bin/env python3
"""cares_whole_interp.py — STATUS-vir row 788's acceptance: T's TERM for the whole of c-ares ares_create_query 1.12.0 (the W twin,
--heap-cap --out-tag --gep-chain, layer modes) computes what the C computes, case by case. No Lean.
usage: python3 -I tools/cares_whole_interp.py OUTDIR [--hardened]   (from brownfield/; OUTDIR must not exist: the native binary
       goes there; --hardened runs ONE mode instead, layer + no-default + PREDICTIONS-HARDENED-KJ-0's --movechk --poison-join;
       --bound runs ONLY the six boundary names of cares_whole_spec.py, around the 255-byte check, in all three modes)

The native side is the VERBATIM function (cares_create_query_whole.c, which cares_w_check.py ties to the W twin on every case),
built with a driver that prints, per case, the return code, *buflenp and the buffer's bytes. The term side is T's interp on the
W twin's term: `name` an i8 region holding the name and its NUL; `bufp` and `buflenp` one-cell regions; the heap region (the
malloc's, info['heapcap']) of EXACTLY the size the C asks for (strlen + 2 + 12 + 4, + 11 when max_udp_size != 0), filled with junk.
Per case: the return codes equal; *bufp's tag is 1 exactly when the C's *bufp is non-NULL; *buflenp equal; the first buflen bytes
equal. The population: cares_native.names() x max_udp_size {0, 1280} x rd {0, 1}, id 0x1234, class 1, type 1. A planted
mutant of the IR (the header's zero fill writes 1) must disagree, or the comparison is blind.
Exit 0 when both layer modes agree on every case and the mutant does not. Prints no absolute path.
LIMITS: T's interpreter, not the Lean semantics (the term is not yet through the chain); the heap region's size is the
contract's (the allocator returns exactly what was asked); native arm64, -O0, ASan."""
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
int ares_create_query(const char *, int, int, unsigned short, int, unsigned char **, int *, int);
int main(void) {
  char hex[4096]; char name[2048];
  while (fgets(hex, sizeof hex, stdin)) {
    size_t n = strlen(hex); while (n && (hex[n-1] == '\n' || hex[n-1] == '\r')) hex[--n] = 0;
    size_t k = 0; for (size_t i = 0; i + 1 < n; i += 2) { unsigned v; sscanf(hex + i, "%2x", &v); name[k++] = (char)v; }
    name[k] = 0;
    for (int udp = 0; udp <= 1280; udp += 1280) for (int rd = 0; rd <= 1; rd++) {
      unsigned char *b = 0; int l = -7;
      int rc = ares_create_query(name, 1, 1, 0x1234, rd, &b, &l, udp);
      printf("%d %d %d ", rc, l, b != 0);
      for (int i = 0; b && i < l; i++) printf("%02x", b[i]);
      printf("\n");
      free(b);
    }
  }
  return 0;
}
'''
FLAGS = dict(heapcap=True, outtag=True, gepchain=True, capvar=True)
MODES = [('layer', dict(layer=True)), ('layer-nodefault', dict(layer=True, nodefault=True))]
# --hardened (row 787 step 4): the term a hardened chain would prove, PREDICTIONS-HARDENED-KJ-0's intake flags added; the default
# run is unchanged (two modes), and the mutant must disagree in every mode that runs
HARDENED = [('layer-nodefault-mcvj', dict(layer=True, nodefault=True, movechk=True, poison_join=True))]


def load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def native(out, pop):
    drv, exe = os.path.join(out, 'driver.c'), os.path.join(out, 'native')
    with open(drv, 'w', encoding='utf-8') as f:
        f.write(DRIVER)
    r = subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-o', exe, drv, os.path.join(OBJ, 'cares_create_query_whole.c')],
                       capture_output=True, text=True)
    if r.returncode:
        sys.exit('native build rc %d: %s' % (r.returncode, r.stderr[-300:]))
    p = subprocess.run([exe], input=''.join(bytes(b & 0xff for b in nm).hex() + '\n' for nm in pop), capture_output=True, text=True)
    if p.returncode or 'AddressSanitizer' in p.stderr:
        sys.exit('native run rc %d' % p.returncode)
    return [ln.split(' ') for ln in p.stdout.splitlines()]


def run_term(T, prog, heap, nm, udp, rd):
    cells = [b & 0xff for b in nm] + [0]
    size = len(nm) + 2 + 12 + 4 + (11 if udp else 0)
    H = {j: c for j, c in enumerate(cells)}
    H[1000], H[2000] = 77, 77
    H.update({3000 + j: 171 for j in range(size)})
    args = {'name': ('cap', 0), 'dnsclass': 1, 'type': 1, 'id': 0x1234, 'rd': rd, 'bufp': ('cap', 1000),
            'buflenp': ('cap', 2000), 'max_udp_size': udp, heap: ('cap', 3000)}
    r = T.interp(prog, args, {'H': H, 'R': {0: len(cells), 1000: 1, 2000: 1, 3000: size}}, fuel=10 ** 6)
    if r[0] != 'done':
        return ('NOT DONE', r[:2])
    v = r[1][-1]
    rc = v - (1 << 32) if v >= 1 << 31 else v
    st = r[3]['H']
    bl = st.get(2000)
    bl = bl - (1 << 32) if isinstance(bl, int) and bl >= 1 << 31 else bl
    data = ''.join('%02x' % st[3000 + j] for j in range(bl)) if st.get(1000) == 1 and isinstance(bl, int) and bl > 0 else ''
    return (rc, bl, st.get(1000), data)


def compare(T, text, pop, nat, label, modes=MODES):
    out = {}
    for mname, mkw in modes:
        prog, info, _ = T.translate(text, **mkw, **FLAGS)
        heap = info['heapcap'][0][0]
        bad, shown, k = 0, [], 0
        for nm in pop:
            for udp in (0, 1280):
                for rd in (0, 1):
                    rc_s, bl_s, nonnull_s, data_s = nat[k]
                    k += 1
                    got = run_term(T, prog, heap, nm, udp, rd)
                    want = (int(rc_s), int(bl_s), 1 if nonnull_s == '1' else 0, data_s if nonnull_s == '1' else '')
                    if got != want:
                        bad += 1
                        if len(shown) < 3:
                            shown.append((bytes(b & 0xff for b in nm).hex(), udp, rd, got, want))
        out[mname] = (k, bad, shown)
        print(f'{label} {mname}: cases={k} disagreements={bad}')
        for x in shown:
            print('   ', x)
    return out


def main(argv):
    out = argv[1]
    os.makedirs(out)
    sys.path.insert(0, HERE)
    T = load('llvm2s1', 'llvm2s1.py')
    cn = load('cares_native', 'cares_native.py')
    bound = '--bound' in argv[2:]
    # --bound (row 791): ONLY cares_whole_spec.bound_names(), the six names around the 255-byte check (:234) that cares_native's
    # population never reaches, in all three modes
    pop = load('cares_whole_spec', 'cares_whole_spec.py').bound_names() if bound else cn.names()
    nat = native(out, pop)
    text = open(os.path.join(OBJ, 'cares_create_query_w.O0.ll'), encoding='utf-8').read()
    hard = '--hardened' in argv[2:]
    modes = MODES + HARDENED if bound else HARDENED if hard else MODES
    res = compare(T, text, pop, nat, 'term', modes)
    anchor = 'store i8 0, ptr %arrayidx'
    first = text.find(anchor)
    mut = text[:first] + 'store i8 1, ptr %arrayidx' + text[first + len(anchor):] if first >= 0 else None
    mres = compare(T, mut, pop, nat, 'mutant', modes) if mut else None
    ok = (all(b == 0 for _, b, _ in res.values()) and mres is not None and all(b > 0 for _, b, _ in mres.values()))
    where, where_m = (('modes ' + ', '.join(m for m, _ in modes),) * 2 if bound else ('both layer modes', 'both') if not hard
                      else ('mode ' + modes[0][0],) * 2)
    print(f'VERDICT: names={len(pop)}; the term agrees with the C on every case in {where}: '
          f'{all(b == 0 for _, b, _ in res.values())}; the mutant (first `store i8 0` -> 1) disagrees in {where_m}: '
          f'{mres is not None and all(b > 0 for _, b, _ in mres.values())} -> {"HOLDS" if ok else "FAILS"}')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
