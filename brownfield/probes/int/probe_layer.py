#!/usr/bin/env python3
"""probe_layer.py — O111 item 2 (PREDICTIONS-T-LAYER TL1-TL3): T in LAYER mode against the NATIVE binary of the same C.

For each probe: T's verdict with layer=True, then, for every input, T's reference interpreter against a native build of the same C
under AddressSanitizer AND UndefinedBehaviorSanitizer (-fno-sanitize-recover=undefined), one process per input.
  AGREE  : equal values (T's `bits N` read signed or unsigned by the C return type), or T FAULTS (an arithmetic or an index fault)
           where native reports UB or an ASan error at the same input.
  DISAGREE: anything else, including a T stuck that is not a fault (a T bug) and a native ERROR.
Every expected value is the native binary's, never typed here.
usage: probe_layer.py [--t PATH_TO_llvm2s1.py]   rc 0 = every probe ran; the TL lines are the result, not the rc.
"""
import importlib.util, os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
args = sys.argv[1:]
tpath = args[args.index('--t') + 1] if '--t' in args else os.path.join(here, '..', '..', 'tools', 'llvm2s1.py')
spec = importlib.util.spec_from_file_location('T', tpath); T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)

CT = {'s32': 'int32_t', 'u32': 'uint32_t', 's64': 'int64_t'}
# name, parameter C types, return C type, inputs (scalar probes)
SCALAR = [
    ('u32_add', ['u32'], 'u32', [[0], [1], [2 ** 31 - 1], [2 ** 31], [2 ** 32 - 1]]),
    ('s32_ovf', ['s32'], 's32', [[0], [-1], [2 ** 31 - 2], [2 ** 31 - 1], [-2 ** 31]]),
    ('ucmp', ['s32', 's32'], 's32', [[0, 0], [-1, 0], [0, -1], [5, 7], [-5, -7], [-2 ** 31, 2 ** 31 - 1]]),
    ('zext_bool', ['s32', 's32'], 's32', [[0, 1], [1, 0], [-1, -1], [-2 ** 31, 2 ** 31 - 1]]),
    ('trunc8', ['s32'], 's32', [[0], [255], [256], [-1], [2 ** 31 - 1], [-2 ** 31]]),
    ('shl32', ['u32', 'u32'], 'u32', [[1, 0], [1, 31], [1, 32], [3, 33], [2 ** 32 - 1, 4]]),
    ('udiv32', ['u32', 'u32'], 'u32', [[7, 2], [0, 5], [5, 0], [2 ** 32 - 1, 1], [2 ** 32 - 1, 2 ** 32 - 1]]),
    ('and64', ['s64', 's64'], 's64', [[0, 0], [-1, 5], [2 ** 63 - 1, -1], [-2 ** 63, -1], [-2 ** 63, 2 ** 63 - 1]]),
    # row 511 (STATUS-vir, after item 2's close): C bools, read back by `trunc i8 to i1`, negated by `xor i1 x, true`
    ('bool_logic', ['s32', 's32'], 's32', [[0, 1], [1, 0], [7, 8], [7, 7], [8, 7], [-1, 7], [7, -2 ** 31]]),
    # row 516 (PREDICTIONS-T-PHI): C's && and ||, an i1 phi at the merge; inputs reach both edges of each phi
    ('land', ['s32', 's32'], 's32', [[1, 1], [1, 0], [0, 1], [-1, -1], [2 ** 31 - 1, 2 ** 31 - 1], [-2 ** 31, 5]]),
    ('lor', ['s32', 's32'], 's32', [[1, 1], [1, 0], [0, 1], [-1, -1], [2 ** 31 - 1, -2 ** 31], [-2 ** 31, 5]]),
]
# name, element C type, inputs (n, 16 bytes): the (const T *src, int32_t n) probes
POINTER = [
    ('sx8', 'int8_t', [(0, [0] * 16), (3, [127] + [0] * 15), (3, [128] + [0] * 15), (-5, [255] + [0] * 15)]),
    ('copy_len', 'uint8_t', [(5, list(range(16))), (16, list(range(16))), (99, list(range(16))), (0, [7] * 16), (-1, [7] * 16)]),
]
WID = {'s32': 32, 'u32': 32, 's64': 64}


def main_src(name, ps, rt):
    decl = ', '.join(CT[p] for p in ps)
    rd = ' '.join(['%lld'] * len(ps))
    vs = ', '.join('&a%d' % k for k in range(len(ps)))
    call = ', '.join('(%s)a%d' % (CT[p], k) for k, p in enumerate(ps))
    return ('#include <stdio.h>\n#include <stdint.h>\n%s %s(%s);\nint main(void) { long long %s;\n'
            '  if (scanf("%s", %s) != %d) return 2;\n  printf("%%lld\\n", (long long)%s(%s)); return 0; }\n'
            % (CT[rt], name, decl, ', '.join('a%d' % k for k in range(len(ps))), rd, vs, len(ps), name, call))


def main_ptr(name, et):
    return ('#include <stdio.h>\n#include <stdint.h>\nint32_t %s(const %s *src, int32_t n);\n'
            'int main(void) { int n; %s src[16];\n  if (scanf("%%d", &n) != 1) return 2;\n'
            '  for (int j = 0; j < 16; j++) { int b; if (scanf("%%d", &b) != 1) return 2; src[j] = (%s)b; }\n'
            '  printf("%%d\\n", %s(src, n)); return 0; }\n' % (name, et, et, et, name))


def native(td, name, src, line):
    exe = os.path.join(td, name)
    if not os.path.exists(exe):
        m = os.path.join(td, name + '_main.c')
        open(m, 'w').write(src)
        subprocess.run(['clang', '-O0', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=undefined',
                        '-fno-omit-frame-pointer', '-o', exe, m, os.path.join(here, name + '.c')], check=True, capture_output=True)
    r = subprocess.run([exe], input=line + '\n', capture_output=True, text=True)
    if 'runtime error' in r.stderr:
        return 'UB'
    if 'AddressSanitizer' in r.stderr:
        return 'ASAN'
    return int(r.stdout.split()[0]) if r.returncode == 0 else 'ERROR rc=%d' % r.returncode


def t_run(prog, a, H, signed):
    r = T.interp(prog, a, H)
    if r[0] == 'done':
        v = r[1]
        if v[0] != 'bits':
            return ('value', v)
        return ('value', T._sx(v[2], v[1]) if signed else v[2])
    if r[0] == 'stuck':
        why = r[1]
        return ('fault', why) if ('arith fault' in why or 'index fault' in why) else ('stuck', why)
    return r


def agree(t, n):
    if t[0] == 'value':
        return isinstance(n, int) and t[1] == n
    return t[0] == 'fault' and n in ('UB', 'ASAN')


NODEF = {'nodefault': True} if '--no-default' in args else {}   # row 517 (TP2): T's dispatcher with its last tag unguarded
if NODEF:
    print('probe_layer: --no-default (T dispatchers end with their last block, not the canonical fault)')


def verdict(name):
    try:
        prog, _, _ = T.translate(open(os.path.join(here, name + '.O0.ll')).read(), layer=True, **NODEF)
        if NODEF:   # the flag binds iff it removed exactly the one default (another canonical-fault app may stay legitimately)
            p0, _, _ = T.translate(open(os.path.join(here, name + '.O0.ll')).read(), layer=True)
            k0, k1 = repr(p0).count(repr(T.FAULT)), repr(prog).count(repr(T.FAULT))
            if k1 != k0 - 1:
                return None, 'REFUSED: --no-default did not bind (canonical-fault apps %d -> %d)' % (k0, k1)
        return prog, 'ACCEPTED'
    except T.Reject as e:
        return None, 'REJECTED: %s' % e


dis, runs, accepted, faults = 0, 0, {}, {}
with tempfile.TemporaryDirectory() as td:
    for name, ps, rt, ins in SCALAR:
        p, v = verdict(name)
        accepted[name] = p is not None
        print('%s: T(layer) %s' % (name, v))
        if not p:
            continue
        names = [n for _, n in T.translate(open(os.path.join(here, name + '.O0.ll')).read(), layer=True)[1]['params']]
        for a in ins:
            t = t_run(p, dict(zip(names, a)), {'H': {}, 'R': {}}, rt.startswith('s'))
            n = native(td, name, main_src(name, ps, rt), ' '.join(map(str, a)))
            ok = agree(t, n)
            runs += 1; dis += not ok
            if t[0] == 'fault':
                faults.setdefault(name, []).append(a)
            print('  %-8s args=%r  T=%r  native=%r' % ('AGREE' if ok else 'DISAGREE', a, t, n))
    for name, et, ins in POINTER:
        p, v = verdict(name)
        accepted[name] = p is not None
        print('%s: T(layer) %s' % (name, v))
        if not p:
            continue
        for n_, src in ins:
            st = {'H': {j: src[j] for j in range(16)}, 'R': {0: 16}}
            t = t_run(p, {'src': ('cap', 0), 'n': n_}, st, True)
            n = native(td, name, main_ptr(name, et), ' '.join(map(str, [n_] + src)))
            ok = agree(t, n)
            runs += 1; dis += not ok
            print('  %-8s n=%d src[0]=%d  T=%r  native=%r' % ('AGREE' if ok else 'DISAGREE', n_, src[0], t, n))
retired = ['u32_add', 'trunc8', 'shl32', 'udiv32', 'and64']
print('TL1 retired ACCEPTED: %d of %d %s' % (sum(accepted.get(r, False) for r in retired), len(retired),
                                            [r for r in retired if not accepted.get(r)] or ''))
print('TL2 disagreements: %d of %d runs over %d accepted probes' % (dis, runs, sum(accepted.values())))
print('TL3 s32_ovf fault set: %r' % faults.get('s32_ovf', []))
print('row 511 bool_logic ACCEPTED: %s' % accepted.get('bool_logic'))
