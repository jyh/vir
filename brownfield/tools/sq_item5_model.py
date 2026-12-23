"""sq_item5_model.py — STATUS-vir row 598 (PREDICTIONS-SUMCOPY-SQUARE SQ4): the counts the item-5 measurement must reproduce,
derived from the three C sources BY A MODEL OF THEIR LOOPS, never by running T or the native binary.

The grid: n in -3..20, L in 0..20 (src is exactly L cells, src[j] = j + 1), buf 16 cells. Each program is modelled from its
source line by line (object/sum_copy.c, object/plant_R1.c, object/plant_R2.c):
  sum_copy: m = min(n, 16); for i in 0 .. m-1: load src[i], store buf[i], s += buf[i]
  plant_R1: m = min(n, 16); for i in 0 .. m  : the same body (line 6: `i <= n`)
  plant_R2: m = min(n, 17); for i in 0 .. m-1: the same body (line 4: `n > 17`)
The first out-of-range access stops the run: a load past src's L cells is READ, a store past buf's 16 is WRITE (the load comes
first in the body). The model prints, per plant, how its result compares with sum_copy's on the same input.
"""
import sys

CLAMP = {'sum_copy': 16, 'plant_R1': 16, 'plant_R2': 17}
INCL = {'sum_copy': False, 'plant_R1': True, 'plant_R2': False}
NS = range(-3, 21)
LS = range(0, 21)


def run(prog, n, L):
    m = min(n, CLAMP[prog])
    hi = m + 1 if INCL[prog] else m
    s = 0
    for i in range(0, hi):
        if i >= L:
            return 'FAULT:READ'
        if i >= 16:
            return 'FAULT:WRITE'
        s += i + 1
    return s


def table():
    return {(p, n, L): run(p, n, L) for p in CLAMP for n in NS for L in LS}


def compare(t, plant):
    c = {'both_done_equal': 0, 'both_done_differ': 0, 'plant_fault_fix_done': 0, 'plant_done_fix_fault': 0, 'both_fault': 0}
    for n in NS:
        for L in LS:
            a, b = t[(plant, n, L)], t[('sum_copy', n, L)]
            fa, fb = isinstance(a, str), isinstance(b, str)
            if not fa and not fb:
                c['both_done_equal' if a == b else 'both_done_differ'] += 1
            elif fa and not fb:
                c['plant_fault_fix_done'] += 1
            elif not fa and fb:
                c['plant_done_fix_fault'] += 1
            else:
                c['both_fault'] += 1
    return c


def kinds(t, prog):
    k = {}
    for n in NS:
        for L in LS:
            r = t[(prog, n, L)]
            key = r if isinstance(r, str) else 'done'
            k[key] = k.get(key, 0) + 1
    return k


if __name__ == '__main__':
    t = table()
    print('model: grid %d inputs per program (n %d..%d, L %d..%d)' % (len(NS) * len(LS), NS[0], NS[-1], LS[0], LS[-1]))
    for p in CLAMP:
        print('model kinds %s: %s' % (p, ' '.join('%s=%d' % kv for kv in sorted(kinds(t, p).items()))))
    for p in ('plant_R1', 'plant_R2'):
        print('model vs sum_copy %s: %s' % (p, ' '.join('%s=%d' % kv for kv in compare(t, p).items())))
    sys.exit(0)
