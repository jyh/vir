#!/usr/bin/env python3
"""cjson_invariants.py (row 919, PREDICTIONS-CJSON-INV): are CjsonSpec's modes the loop invariants of T's term of cJSON_Minify v1.7.10? Asked by running, before any proof.
T's own interpreter runs the hardened term (cut_planner.PRICED `cjson_j`) on every input of the two native tables. At every arrival at one of the four loop headers, with s the string,
n = |s| + 1, w the write index (into) and j the read index (json), it is checked that
  I1  0 <= w <= j <= |s|
  I2  the cells from j on are what they were at the start
  I3  the string's kept bytes are the first w cells and then what `mini` keeps of s from j on, in the header's mode (both sides None where the text is not closed)
  I4  since the arrival before, j went up, or the header went from the outer loop to an inner one at the same j
The headers and their modes: b3 top, b15 line, b23 block, b32 string (tools/back_edges.py has the four headers).
usage (from brownfield/): python3 -I -B tools/cjson_invariants.py    (six processes, about a minute; exit 0 iff all hold and each of the four wrong versions fails somewhere)
Limits: strings of at most 40 bytes; T's interpreter, not L1's or L2's Lean semantics; it says that the statement is true at these arrivals, and nothing of how hard it is to prove."""
import importlib.util, inspect, os, sys
from collections import Counter
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    old, sys.argv = sys.argv, [name]
    try:
        spec.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


S = load('cjson_spec', f'{HERE}/cjson_spec.py')
T = load('T', f'{HERE}/llvm2s1.py')
MODE = {3: S.TOP, 15: S.LINE, 23: S.BLOCK, 32: S.STR}
WRONG = ('W1 the block loop in the mode top', 'W2 w < j', 'W3 the cells from w on are untouched', 'W4 j goes up at every arrival')


def from_mode(s, mode):
    """mini from another mode than top: the same pass, started in it by a prefix that keeps nothing, or keeps one quote"""
    pre = {S.TOP: b'', S.LINE: b'//', S.BLOCK: b'/*\x01', S.STR: b'"'}[mode]
    out = S.mini(pre + s)
    return out if out is None or mode != S.STR else out[1:]


def traced():
    """T.interp with one line added: a call of HOOK at each application, with the argument and the heap"""
    src = inspect.getsource(T.interp)
    a = "            names = f[2]\n"
    assert src.count(a) == 1
    ns = dict(T.__dict__)
    exec(src.replace(a, "            HOOK(x, H)\n" + a), ns)
    return ns


def tup(x, k):
    for _ in range(k):
        x = x[2]
    return x[1]


def one(s):
    n, start, whole = len(s) + 1, list(s) + [0], S.mini(s)
    bad, seen, wrong, prev = Counter(), Counter(), Counter(), []

    def hook(x, H):
        if x[0] != 'pair' or x[1][0] != 'int' or x[1][1] not in MODE:
            return
        b, w, j = x[1][1], tup(x, 1)[1], tup(x, 2)[1]
        cells = [H[i] for i in range(n)]
        seen[b] += 1
        if not 0 <= w <= j < n:
            bad['I1'] += 1
            return
        bad['I2'] += cells[j:] != start[j:]
        rest = from_mode(s[j:], MODE[b])
        bad['I3'] += whole != (None if rest is None else cells[:w] + rest)
        ok4 = not prev or j > prev[-1][1] or (j == prev[-1][1] and prev[-1][0] == 3 and b != 3)
        bad['I4'] += not ok4
        if b == 23:
            r2 = from_mode(s[j:], S.TOP)
            wrong[0] += whole != (None if r2 is None else cells[:w] + r2)
        wrong[1] += not w < j
        wrong[2] += cells[w:] != start[w:]
        wrong[3] += bool(prev) and not j > prev[-1][1]
        prev.append((b, j))
    NS['HOOK'] = hook
    r = NS['interp'](PROG, {'json': ('cap', 0)}, {'H': dict(enumerate(start)), 'R': {0: n}})
    end = r[0] if r[0] != 'stuck' or r[1].startswith('load index fault p=0') else 'odd'
    if (whole is None) != (end == 'stuck') or end not in ('done', 'stuck'):
        bad['end'] += 1
    return bad, seen, wrong, end


def init():
    global NS, PROG
    CP = load('cut_planner', f'{HERE}/cut_planner.py')
    (_, ll, flags, _), = [p for p in CP.PRICED if p[0] == 'cjson_j']
    PROG, info, _ = T.translate(open(f'{os.path.dirname(HERE)}/{ll}').read(), **flags)
    assert info['layout'] and info['slots'], info
    NS = traced()


if __name__ == '__main__':
    X = [s for p in (S.SHORT, S.LONG) for s, _, _ in S.table(p)]
    bad, seen, wrong, end = Counter(), Counter(), Counter(), Counter()
    with Pool(6, init) as pool:
        for b, c, w, e in pool.imap_unordered(one, X, 64):
            bad.update(b), seen.update(c), wrong.update(w)
            end[e] += 1
    print(f'inputs {len(X)}: {dict(end)}; arrivals at b3, b15, b23, b32: {[seen[b] for b in MODE]}')
    print('failures:', {k: bad[k] for k in ('I1', 'I2', 'I3', 'I4', 'end')})
    for i, t in enumerate(WRONG):
        print(f'  {t}: fails at {wrong[i]} arrivals')
    ok = not sum(bad.values()) and all(seen[b] for b in MODE) and all(wrong[i] for i in range(4))
    print('CJSON-INVARIANTS-END', 'ok' if ok else 'NOT ok')
    sys.exit(not ok)
