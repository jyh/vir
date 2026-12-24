#!/usr/bin/env python3
"""tools/sudo_own_check.py: row 1124, asked before any pin: no Lean, no machine code.
usage: python3 -I -B tools/sudo_own_check.py <this tools dir>          about two minutes, one process

sudo's packed loop (CVE-2021-3156, sudo 1.9.5p1) at the `size` that sudo's CALLER computes: the lengths of the k arguments, and one
cell for each. When is the text that the loop writes longer than that? The loop is `p1out` of sudo_p1_domain.py (row 1059's spec,
`p1Out` in Brownfield/SudoP1Spec.lean); the cells are CHUNKS, each without a NUL and with a NUL behind it: the k arguments first,
then what lies behind them. A chunk HITS the bug when it ends in a backslash that is not itself escaped (`hitsBug`); `unesc` is
sudo's right unescape of one chunk. READ = the chunks up to the k-th one that does not hit, where there are k such.
  C1  there is a text exactly when k chunks do not hit;
  C2  its length is the sum of |unesc c| over READ, and k;
  C3  so at the caller's own size it is longer by (the sum of |unesc c| over READ) - (the sum of |a| over the k arguments), and it
      does not fit exactly when that is more than 0;
  C4  where no argument hits, READ is the k arguments and the text fits;
  C5  the test's own `has_bug` is "an argument hits" (on sudo_test.py's inputs only).
Two sentences that the twin for the other program has and that are FALSE here; each needs a counterexample, the smallest is printed:
  F1  an argument hits and there is a text  ->  the text does not fit;
  F2  an argument hits  ->  there is a text.
Mutants of C1 to C3, each has to fail on a case: M1 a space for every chunk read (|READ| in place of k); M2 no backslash is dropped
(|c| in place of |unesc c|); M3 a backslash before a space is dropped too; M4 only the arguments are counted on the left of C3;
M5 READ ends by the hits among the ARGUMENTS only (k + their number of chunks).
Populations: G1 every memory of 1 to 3 chunks of at most 3 bytes over 'a' ' ' TAB '\\', with k from 1 to the number of chunks;
G2 1 to 5 chunks of at most 2 bytes over 'a' ' ' '\\', the same k; T the 1,003 inputs of s4/sudo_test.py (C5 on T only).
LIMITS: `hitsBug` is transcribed by hand from the Lean definition; a count of cases, not a proof; where the loop reads behind the
cells the spec has no text, and what a machine does there is not asked; G1 and G2 have no byte of 128 or more (T has); no chunk is
longer than 3 bytes in G1, 2 in G2, 8 in T's arguments.
Exit 0 iff C1 to C5 hold on every case, F1 and F2 each fail on one and every mutant fails on one."""
import importlib.util
import itertools
import os
import sys
from collections import Counter

sys.dont_write_bytecode = True
TOOLS = os.path.abspath(sys.argv[1])
sys.path.insert(0, TOOLS)
import sudo_d6_native as N  # noqa: E402
import sudo_p1_domain as DOM  # noqa: E402


def load(n, p):
    s = importlib.util.spec_from_file_location(n, p)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def hits(a):
    """hitsBug of Brownfield/GreenUnescD6P1V.lean, clause by clause"""
    i = 0
    while True:
        if len(a) - i == 0:
            return False
        if len(a) - i == 1:
            return a[i] == 92
        i += 2 if a[i] == 92 and not N.isSp(a[i + 1]) else 1


def unesc_sp(a):
    """M3: a wrong unescape that drops a backslash before a space too"""
    out, i = [], 0
    while i < len(a):
        if i + 1 < len(a) and a[i] == 92:
            out.append(a[i + 1])
            i += 2
        else:
            out.append(a[i])
            i += 1
    return out


class Chunk:
    __slots__ = ('b', 'n', 'u', 'us', 'hit')

    def __init__(self, b):
        self.b, self.n, self.u, self.us, self.hit = list(b), len(b), len(N.unesc(list(b))), len(unesc_sp(list(b))), hits(list(b))


def read_end(cs, k, among=None):
    """the number of chunks in READ, or None: up to the k-th chunk that does not hit. among: M5's wrong end"""
    if among is not None:
        j = k + sum(c.hit for c in cs[:k])
        return j if j <= len(cs) and not cs[j - 1].hit else None
    for j, c in enumerate(cs):
        k -= not c.hit
        if k == 0:
            return j + 1
    return None


CLAIMS = ('C1', 'C2', 'C3', 'C4')
MUTS = ('M1', 'M2', 'M3', 'M4', 'M5')


def judge(tag, pop, st=None):
    bad, mut, table, over = Counter(), Counter(), Counter(), Counter()
    f1 = f2 = None
    n = c5 = 0
    for cs, k, x in pop:
        n += 1
        cells = [b for c in cs for b in c.b + [0]]
        S = DOM.p1out(k, cells)
        own = sum(c.n + 1 for c in cs[:k])
        j = read_end(cs, k)
        hit = any(c.hit for c in cs[:k])
        bad['C1'] += (S is not None) != (j is not None)
        if not hit:
            bad['C4'] += not (j == k and S is not None and len(S) <= own)
        j5 = read_end(cs, k, among=True)
        if S is None:
            mut['M5'] += j5 is not None
            if hit and (f2 is None or len(cells) < f2[0]):
                f2 = (len(cells), k, cells)
            table[(hit, 'no text')] += 1
            continue
        R = cs[:j] if j is not None else []
        want = sum(c.u for c in R) + k
        bad['C2'] += len(S) != want
        d = sum(c.u for c in R) - sum(c.n for c in cs[:k])
        bad['C3'] += not (len(S) - own == d and (len(S) > own) == (d > 0))
        mut['M1'] += len(S) != sum(c.u for c in R) + len(R)
        mut['M2'] += len(S) != sum(c.n for c in R) + k
        mut['M3'] += len(S) != sum(c.us for c in R) + k
        mut['M4'] += (len(S) > own) != (sum(c.u for c in cs[:k]) > sum(c.n for c in cs[:k]))
        mut['M5'] += j5 != j
        long = len(S) > own
        table[(hit, 'LONG' if long else 'fits')] += 1
        if hit:
            over[len(S) - own] += 1
            if not long and (f1 is None or len(cells) < f1[0]):
                f1 = (len(cells), k, cells)
        if st is not None:
            c5 += bool(st.has_bug(x)) != hit
    print('%s: %d cases' % (tag, n))
    for key in sorted(table, key=str):
        print('  %s  an argument hits %-5s %-8s %d' % (tag, key[0], key[1], table[key]))
    print('  %s  with a hit and a text, len(text) - own size -> %s' % (tag, dict(sorted(over.items()))))
    ok = True
    for c in CLAIMS:
        print('  %s  %s fails on %d' % (tag, c, bad[c]))
        ok &= bad[c] == 0
    if st is not None:
        print('  %s  C5 fails on %d' % (tag, c5))
        ok &= c5 == 0
    for name, f in (('F1', f1), ('F2', f2)):
        print('  %s  %s %s' % (tag, name, 'has no counterexample' if f is None else 'is false: k = %d, cells %s' % (f[1], f[2])))
    for m in MUTS:
        print('  %s  %s fails on %d' % (tag, m, mut[m]))
    return ok, f1 is not None, f2 is not None, {m: mut[m] > 0 for m in MUTS}


def generated(alpha, maxlen, maxn):
    chunks = [Chunk(t) for L in range(maxlen + 1) for t in itertools.product(alpha, repeat=L)]
    for n in range(1, maxn + 1):
        for cs in itertools.product(chunks, repeat=n):
            for k in range(1, n + 1):
                yield cs, k, None


def tested(st):
    for x in st.inputs().values():
        size, k, m = x
        assert m.endswith(b'\0')
        yield tuple(Chunk(c) for c in m.split(b'\0')[:-1]), k, x


def main():
    st = load('st', os.path.join(os.path.dirname(TOOLS), 's4', 'sudo_test.py'))
    res = [judge('G1', generated([97, 32, 9, 92], 3, 3)), judge('G2', generated([97, 32, 92], 2, 5)), judge('T', tested(st), st)]
    ok = all(r[0] for r in res)
    f1, f2 = any(r[1] for r in res), any(r[2] for r in res)
    dead = [m for m in MUTS if not any(r[3][m] for r in res)]
    print('claims hold: %s; F1 false: %s; F2 false: %s; mutants that fail nowhere: %s' % (ok, f1, f2, dead or 'none'))
    good = ok and f1 and f2 and not dead
    print('SUDO-OWN-CHECK %s' % ('ok' if good else 'FAILED'))
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())
