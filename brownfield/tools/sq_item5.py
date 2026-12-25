"""sq_item5.py — STATUS-vir row 598 (PREDICTIONS-SUMCOPY-SQUARE SQ4): fix-packet item 5, "the patch changes nothing for inputs
that never hit the bug", measured for each plant against sum_copy on a grid, on TWO axes:
  native: clang -O0 + AddressSanitizer, src a heap block of exactly L bytes, one process per input (READ = load, WRITE = store);
  T:      T's reference interpreter (tools/llvm2s1.py interp) on T's default term of each frozen -O0 file, src region 0 of length L.
The grid and the classification are tools/sq_item5_model.py's; the model's counts are the pinned prediction, and this prints
whether each axis reproduces them, and whether the two axes agree run for run.

--mutant-fix  the pinned red: sum_copy's clamp becomes 15 (line 4), its -O0 IR made by object/CMD.txt's recipe in a temp dir.
--no-sentinel drop the sentinel region (below), to show why it is there.
--no-f1       drop F1 (below): the first run's instrument, kept so its reading reproduces.
F1: ASan's malloc(0) on this box returns a block whose first byte READS (0xbe, ASan's fill), so with L = 0 the native axis
read src[0] where the model and T fault (3 runs at the first run). F1 poisons that byte by ASAN_POISON_MEMORY_REGION.
SENTINEL: T's interp places an `alloc` at the highest region end. With L = 0 that end is src's own base, so buf would alias src.
A one-cell region at 5000, which no cap names, keeps buf off src. It changes no access that the program makes.
"""
import os, subprocess, sys, tempfile, importlib.util
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', 'object')
sys.path.insert(0, here)
import sq_item5_model as M

args = sys.argv[1:]
mutant = '--mutant-fix' in args
sentinel = '--no-sentinel' not in args
f1 = '--no-f1' not in args
spec = importlib.util.spec_from_file_location('T', os.path.join(here, 'llvm2s1.py'))
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
MAIN = r'''#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <sanitizer/asan_interface.h>
int32_t sum_copy(const uint8_t *src, int32_t n);
int main(void) {
  int n, L;
  if (scanf("%d %d", &n, &L) != 2) return 2;
  uint8_t *src = (uint8_t *)malloc((size_t)L);
  for (int j = 0; j < L; j++) src[j] = (uint8_t)(j + 1);
  if (F1 && L == 0) ASAN_POISON_MEMORY_REGION(src, 1);
  printf("%d\n", sum_copy(src, n));
  return 0;
}
'''


def native_run(exe, n, L):
    r = subprocess.run([exe], input='%d %d\n' % (n, L), capture_output=True, text=True)
    if r.returncode != 0 and 'AddressSanitizer' in r.stderr:
        return 'FAULT:' + ('READ' if 'READ of size' in r.stderr else 'WRITE' if 'WRITE of size' in r.stderr else '?')
    return int(r.stdout.split()[0]) if r.returncode == 0 else 'ERROR'


def t_run(prog, n, L):
    R = {0: L, 5000: 1} if sentinel else {0: L}
    r = T.interp(prog, {'src': ('cap', 0), 'n': n}, {'H': {j: j + 1 for j in range(L)}, 'R': R})
    if r[0] == 'done':
        return r[1][1] if r[1][0] == 'int' else 'BADVAL'
    if r[0] == 'stuck':
        return 'FAULT:READ' if r[1].startswith('load index fault') else 'FAULT:WRITE' if r[1].startswith('store index fault') else 'STUCK'
    return 'FUEL'


with tempfile.TemporaryDirectory() as td:
    srcs = {p: os.path.join(obj, p + '.c') for p in M.CLAMP}
    lls = {p: os.path.join(obj, p + '.O0.ll') for p in M.CLAMP}
    if mutant:
        text = open(srcs['sum_copy']).read()
        assert text.count('if (n > 16) n = 16;') == 1, 'mutant site not found exactly once'
        srcs['sum_copy'] = os.path.join(td, 'sum_copy.c')
        open(srcs['sum_copy'], 'w').write(text.replace('if (n > 16) n = 16;', 'if (n > 15) n = 15;'))
        lls['sum_copy'] = os.path.join(td, 'sum_copy.O0.ll')
        subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                        '-fdebug-prefix-map=%s=.' % td, '-o', lls['sum_copy'], srcs['sum_copy']], check=True, cwd=td)
    mainc = os.path.join(td, 'main.c'); open(mainc, 'w').write(MAIN)
    exes, progs = {}, {}
    for p in M.CLAMP:
        exes[p] = os.path.join(td, 'native_' + p)
        subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer', '-DF1=%d' % f1, '-o', exes[p],
                        mainc, srcs[p]], check=True)
        progs[p] = T.translate(open(lls[p]).read())[0]
    keys = [(p, n, L) for p in M.CLAMP for n in M.NS for L in M.LS]
    with ThreadPoolExecutor(8) as ex:
        nat = dict(zip(keys, ex.map(lambda k: native_run(exes[k[0]], k[1], k[2]), keys)))
    tt = {k: t_run(progs[k[0]], k[1], k[2]) for k in keys}

model = M.table() if not mutant else None
rc = 0
print('sq_item5: grid %d inputs per program; %s; sentinel %s; F1 %s' % (len(M.NS) * len(M.LS), 'MUTANT fix (clamp 15)' if
      mutant else 'frozen sources', 'on' if sentinel else 'OFF', 'on' if f1 else 'OFF'))
for name, tab in (('native', nat), ('T', tt)):
    for p in M.CLAMP:
        print('%s kinds %s: %s' % (name, p, ' '.join('%s=%d' % kv for kv in sorted(M.kinds(tab, p).items()))))
    for p in ('plant_R1', 'plant_R2'):
        print('%s vs sum_copy %s: %s' % (name, p, ' '.join('%s=%d' % kv for kv in M.compare(tab, p).items())))
    if model is not None:
        off = sum(1 for k in keys if tab[k] != model[k])
        print('%s vs model: %d of %d runs differ' % (name, off, len(keys)))
        rc |= 1 if off else 0
dis = [k for k in keys if nat[k] != tt[k]]
print('native vs T: %d of %d runs differ%s' % (len(dis), len(keys), (' (first: %r native=%r T=%r)' % (dis[0], nat[dis[0]],
      tt[dis[0]])) if dis else ''))
sys.exit(rc | (2 if dis else 0))
