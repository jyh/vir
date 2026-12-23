#!/usr/bin/env python3
"""probe_int.py — Q-2 (f): how T (tools/llvm2s1.py) models C integer arithmetic, measured on three probes, not read off the code.

For each probe: T's verdict (ACCEPTED / REJECTED, rc), and for an accepted one T's reference S1 interpreter against the NATIVE
binary of the same C under AddressSanitizer, one process per input (native built clang -O0 -g -fsanitize=address).
  u32_add   unsigned add (C means wrap)                   expect: REJECTED (flagless add)
  s32_ovf   signed add at INT32_MAX (C: UB)                 expect: ACCEPTED; T FAULTS at INT32_MAX; native returns INT32_MIN
  copy_len  zext i32->i64 of a signed value (a plant)       the soundness question: does T FINISH where the native run faults?
usage: probe_int.py [--mutant PATH_TO_llvm2s1.py]   rc 0 = every probe printed; the verdict lines are the result, not the rc.
"""
import importlib.util, os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
args = sys.argv[1:]
tpath = args[args.index('--mutant') + 1] if '--mutant' in args else os.path.join(here, '..', '..', 'tools', 'llvm2s1.py')
spec = importlib.util.spec_from_file_location('T', tpath); T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)

MAIN_SRC_N = r'''#include <stdio.h>
#include <stdint.h>
int32_t %s(const uint8_t *src, int32_t n);
int main(void) { int n; uint8_t src[16];
  if (scanf("%%d", &n) != 1) return 2;
  for (int j = 0; j < 16; j++) { int b; if (scanf("%%d", &b) != 1) return 2; src[j] = (uint8_t)b; }
  printf("%%d\n", %s(src, n)); return 0; }
'''
MAIN_A = r'''#include <stdio.h>
#include <stdint.h>
int32_t s32_ovf(int32_t a);
int main(void) { int a; if (scanf("%d", &a) != 1) return 2; printf("%d\n", s32_ovf(a)); return 0; }
'''


def t_verdict(name):
    try:
        prog, info, _ = T.translate(open(os.path.join(here, name + '.O0.ll')).read())
        return prog, 'ACCEPTED'
    except T.Reject as e:
        return None, 'REJECTED: %s' % e


def native(td, name, main_src, line):
    exe = os.path.join(td, name)
    if not os.path.exists(exe):
        m = os.path.join(td, name + '_main.c')
        open(m, 'w').write(main_src)
        subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer', '-o', exe, m,
                        os.path.join(here, name + '.c')], check=True, capture_output=True)
    r = subprocess.run([exe], input=line + '\n', capture_output=True, text=True)
    if r.returncode != 0 and 'AddressSanitizer' in r.stderr:
        kind = 'READ' if 'READ of size' in r.stderr else 'WRITE' if 'WRITE of size' in r.stderr else '?'
        return 'FAULT:' + kind
    return int(r.stdout.split()[0]) if r.returncode == 0 else 'ERROR rc=%d' % r.returncode


def t_run(prog, a, H):
    r = T.interp(prog, a, H)
    return ('done', r[1][1]) if r[0] == 'done' else ('stuck', r[1]) if r[0] == 'stuck' else r


src = [7] * 16
with tempfile.TemporaryDirectory() as td:
    p, v = t_verdict('u32_add')
    print('u32_add: T %s' % v)
    p, v = t_verdict('s32_ovf')
    print('s32_ovf: T %s' % v)
    if p:
        for a in (0, 2 ** 31 - 2, 2 ** 31 - 1):
            print('  a=%d  T=%r  native=%r' % (a, t_run(p, {'a': a}, {'H': {}, 'R': {}}), native(td, 's32_ovf', MAIN_A, str(a))))
    p, v = t_verdict('copy_len')
    print('copy_len: T %s' % v)
    if p:
        for n in (5, 16, 99, 0, -1, -3, -2 ** 31):
            st = {'H': {j: src[j] for j in range(16)}, 'R': {0: 16}}
            print('  n=%d  T=%r  native=%r' % (n, t_run(p, {'src': ('cap', 0), 'n': n}, st),
                                               native(td, 'copy_len', MAIN_SRC_N % ('copy_len', 'copy_len'),
                                                      ' '.join(map(str, [n] + src)))))
