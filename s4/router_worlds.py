#!/usr/bin/env python3
"""The router's test worlds (PREDICTIONS-S4-ROUTER.md). usage: router_worlds.py OUT.tsv
One line per world: name TAB class TAB its 87 cells, decimal, separated by blanks. The layout is inputs/L3-programs.md's: cell 0 LEN,
1 CODE, 2 PAY (the payload's offset), 3 to 66 the wire bytes, 67 to 82 the ACL (sender * 4 + topic), 83 to 86 the buckets.
Every random number is the SHA-256 of a fixed seed, the world's name and a counter, so the file is the same on every machine.
Classes: w the five inputs of k7/K7/RouterExits.lean · a authorised or not, every sender and topic · l LEN at its edges · m the magic
bytes · o sender and topic any 32-bit number · v wire cells that are not bytes · r in-contract frames."""
import hashlib, sys

A, K, N, LO, HI = 67, 83, 87, -(1 << 63), (1 << 63) - 1
MAGIC = [49, 71, 83, 77]
PAT = -0x5a5a5a5a5a5a5a5b  # CODE and PAY before the call: never a value the router writes


class Rng:
    def __init__(self, name):
        self.name, self.n = name, 0

    def u64(self):
        self.n += 1
        return int.from_bytes(hashlib.sha256(f's4-router/{self.name}/{self.n}'.encode()).digest()[:8], 'little')

    def below(self, k):
        return self.u64() % k

    def pick(self, xs):
        return xs[self.below(len(xs))]


def frame(r, sender, topic, acl=1, tokens=5, length=24):
    """A world whose wire bytes are random but for the magic, sender and topic, and whose other ACL cells and buckets are random."""
    c = [length, PAT, PAT] + [r.below(256) for _ in range(64)] + [r.below(3) for _ in range(16)] + [r.below(9) for _ in range(4)]
    c[3:7] = MAGIC
    for o, x in ((7, sender), (11, topic)):
        c[o:o + 4] = list(x.to_bytes(4, 'little'))
    if sender < 4 and topic < 4:
        c[A + 4 * sender + topic] = acl
    if sender < 4:
        c[K + sender] = tokens
    return c


def sparse(cells):
    c = [0] * N
    for i, v in cells:
        c[i] = v
    return c


def worlds():
    m = list(zip(range(3, 7), MAGIC))
    yield 'w-trunc', 'w', sparse([(0, 10), *m, (A, 1), (K, 5)])
    yield 'w-magic', 'w', sparse([(0, 24), (3, 0), *m[1:], (A, 1), (K, 5)])
    yield 'w-acl', 'w', sparse([(0, 24), *m, (A, 0), (K, 5)])
    yield 'w-rate', 'w', sparse([(0, 24), *m, (A, 1), (K, 0)])
    yield 'w-emit', 'w', sparse([(0, 24), *m, (A, 1), (K, 5)])
    for s in range(4):
        for t in range(4):
            for acl in (0, 1, 2, -1):
                for tok in (-1, 0, 1, HI):
                    n = f'a-{s}{t}-{acl}-{tok}'
                    yield n, 'a', frame(Rng(n), s, t, acl, tok)
    for ln in (LO, -1, 0, 1, 23, 24, 25, 1500, HI):
        for k in range(8):
            n = f'l-{ln}-{k}'
            r = Rng(n)
            yield n, 'l', frame(r, r.below(4), r.below(4), length=ln)
    for bit in range(32):
        n = f'm-bit{bit}'
        r = Rng(n)
        c = frame(r, r.below(4), r.below(4))
        c[3 + bit // 8] ^= 1 << bit % 8
        yield n, 'm', c
    for k in range(32):
        n = f'm-any{k}'
        r = Rng(n)
        c = frame(r, r.below(4), r.below(4))
        c[3:7] = [r.below(256) for _ in range(4)]
        yield n, 'm', c
    for k in range(128):
        n = f'o-{k}'
        r = Rng(n)
        big = [lambda: r.below(4), lambda: 4 + r.below(20), lambda: r.below(1 << 32), lambda: (1 << 32) - 1 - r.below(3)]
        yield n, 'o', frame(r, r.pick(big)(), r.pick(big)())
    for k in range(128):
        n = f'v-{k}'
        r = Rng(n)
        c = frame(r, r.below(4), r.below(4))
        odd = [lambda: -1, lambda: 256, lambda: LO, lambda: HI, lambda: 1 << 39, lambda: (1 << 39) - 1, lambda: -(1 << 39),
               lambda: r.u64() - (1 << 63), lambda: r.below(1 << 20) - (1 << 19)]
        for _ in range(1 + r.below(3)):
            c[3 + r.below(12)] = r.pick(odd)()
        yield n, 'v', c
    for k in range(512):
        n = f'r-{k}'
        r = Rng(n)
        yield n, 'r', frame(r, r.below(4), r.below(4), r.below(2) if r.below(4) == 0 else 1, r.below(4), 16 + r.below(64))


if __name__ == '__main__':
    W = list(worlds())
    assert len({n for n, _, _ in W}) == len(W) and all(len(c) == N and all(LO <= v <= HI for v in c) for _, _, c in W)
    b = ''.join(f'{n}\t{k}\t{" ".join(map(str, c))}\n' for n, k, c in W).encode()
    open(sys.argv[1], 'wb').write(b)
    by = {}
    for _, k, _ in W:
        by[k] = by.get(k, 0) + 1
    print('worlds', len(W), by, 'sha256', hashlib.sha256(b).hexdigest())
