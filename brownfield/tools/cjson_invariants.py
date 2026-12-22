#!/usr/bin/env python3
"""cjson_invariants.py (row 919, PREDICTIONS-CJSON-INV): are CjsonSpec's modes the loop invariants of T's term of cJSON_Minify v1.7.10? Asked by running, before any proof.
T's own interpreter runs the hardened term (cut_planner.PRICED `cjson_j`) on every input of the two native tables. At every arrival at one of the four loop headers, with s the string,
n = |s| + 1, w the write index (into) and j the read index (json), it is checked that
  J1  0 <= w <= j <= |s|, where the text is closed (`minify s` is not None); and j <= |s| + 1 in any case
  J2  the cells from w on are what they were at the start
  J3  the string's kept bytes are the first w cells and then what `mini` keeps of s from j on, in the header's mode (both sides None where the text is not closed)
  J4  j goes up from one arrival at b3 to the next; and from one arrival at an inner header to the next with no b3 between, by 1 (b15, b23) or by 1 or 2 (b32)
The headers and their modes: b3 top, b15 line, b23 block, b32 string (tools/back_edges.py has the four headers).
usage (from brownfield/): python3 -I -B tools/cjson_invariants.py    (six processes, about 20 seconds; exit 0 iff all hold and each of the five wrong versions fails somewhere)
The first version of the statements (I1 to I4, at a53e1c5f) was wrong in three places: PREDICTIONS-CJSON-INV, Addendum 1.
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
WRONG = ('W1 the block loop in the mode top', 'W2 w < j', 'W3 the cells from w - 1 on are untouched', 'W4 j goes up at every arrival', 'W5 J1 with no premise on the text')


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
    bad, seen, wrong, prev, outer = Counter(), Counter(), Counter(), [], []

    def hook(x, H):
        if x[0] != 'pair' or x[1][0] != 'int' or x[1][1] not in MODE:
            return
        b, w, j = x[1][1], tup(x, 1)[1], tup(x, 2)[1]
        cells = [H[i] for i in range(n)]
        seen[b] += 1
        low = 0 <= w <= j < n
        bad['J1'] += not low if whole is not None else not 0 <= w <= j <= n
        wrong[4] += not low
        bad['J2'] += cells[w:] != start[w:]
        wrong[2] += w > 0 and cells[w - 1:] != start[w - 1:]
        if j == n:                      # behind the buffer: the next load is the fault, and there is no text left to speak of
            prev.append((b, j))
            outer.append(j)
            return
        rest = from_mode(s[j:], MODE[b])
        bad['J3'] += whole != (None if rest is None else cells[:w] + rest)
        if b == 3:
            bad['J4'] += bool(outer) and not j > outer[-1]
            outer.append(j)
        elif prev[-1][0] == b:
            bad['J4'] += j - prev[-1][1] not in ((1, 2) if b == 32 else (1,))
        else:
            bad['J4'] += prev[-1][0] != 3 or j - prev[-1][1] != (b == 32)
        if b == 23:
            r2 = from_mode(s[j:], S.TOP)
            wrong[0] += whole != (None if r2 is None else cells[:w] + r2)
        wrong[1] += not w < j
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
    print('failures:', {k: bad[k] for k in ('J1', 'J2', 'J3', 'J4', 'end')})
    for i, t in enumerate(WRONG):
        print(f'  {t}: fails at {wrong[i]} arrivals')
    ok = not sum(bad.values()) and all(seen[b] for b in MODE) and all(wrong[i] for i in range(len(WRONG)))
    print('CJSON-INVARIANTS-END', 'ok' if ok else 'NOT ok')
    sys.exit(not ok)
