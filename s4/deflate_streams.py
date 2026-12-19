#!/usr/bin/env python3
"""deflate_streams.py DIR: the second population of S4 for DEFLATE (PREDICTIONS-S4-DEFLATE-COVER.md): streams aimed at the jumps that none of
the 313 streams turns, at each entry of the length and distance tables, and at the output limit. Built by hand, bit by bit; no compressor.
Writes DIR/<name>.bin and DIR/STREAMS.tsv: name, class, OUTMAX, bytes, sha256, the verdict of the repaired reading, the verdict of the literal
reading. A verdict here is the author's, from the format: A, or R and the program's reason code. The oracles are zlib and the Lean source."""
import hashlib, os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'deflate', 'corpus'))
from gen_corpus import BW, LCG, dynamic_header, fixed_lit

LBASE = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
LEXTRA = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
DBASE = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]
DEXTRA = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]
OM = 40000
TRUNC, STORED, OVER, OVERSUB, INCOMP, INVCODE, BADLIT, FAR, TOOMANY, NOEOB, REPEAT = 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14


def noise(n, seed=1):
    r = LCG(seed)
    for _ in range(50):
        r.next()
    return bytes((r.next() >> 11) & 0xff for _ in range(n))


class W(BW):
    fixed_at = False

    def stored(self, final, data):
        self.put(final, 1), self.put(0, 2)
        while len(self.bits) % 8:
            self.put(0, 1)
        self.put(len(data), 16), self.put(len(data) ^ 0xffff, 16)
        for b in data:
            self.put(b, 8)
        return self

    def fixed(self, final, lits=b''):
        self.put(final, 1), self.put(1, 2)
        self.fixed_at = True
        for b in lits:
            fixed_lit(self, b)
        return self

    def fcopy(self, l, lx, d, dx):
        """a copy in a fixed block by code and extra value: length code 257 + l, distance code d"""
        fixed_lit(self, 257 + l)
        self.put(lx, LEXTRA[l]), self.code(d, 5), self.put(dx, DEXTRA[d])
        return self

    def copy(self, length, dist):
        l = max(i for i in range(29) if LBASE[i] <= length and not (i == 28 and length != 258))
        d = max(i for i in range(30) if DBASE[i] <= dist)
        return self.fcopy(l, length - LBASE[l], d, dist - DBASE[d])

    def end(self):
        fixed_lit(self, 256)
        return self

    def dynamic(self, L, D, hlit=None):
        """a final dynamic block's header: L = {symbol: length}, D = the list of distance lengths. The code-length code is 0 to 15, four bits each."""
        hlit = hlit or max(max(L) + 1, 257)
        dynamic_header(self, hlit, len(D), 19, {i: 4 for i in range(16)})
        for x in [L.get(i, 0) for i in range(hlit)] + D:
            self.code(x, 4)
        self.L = canon([L.get(i, 0) for i in range(hlit)])
        return self

    def repeats(self, hlit, hdist, tokens):
        """a final dynamic block's header whose code-length code has all 19 symbols: 0 to 12 in four bits, 13 to 18 in five. A token is a length,
        or (16, n), (17, n), (18, n): repeat the last length, or 0, n times"""
        cl = {i: 4 if i < 13 else 5 for i in range(19)}
        dynamic_header(self, hlit, hdist, 19, cl)
        C, lens = canon([cl[i] for i in range(19)]), []
        for x in tokens:
            s, n = x if isinstance(x, tuple) else (x, 1)
            self.code(*C[s])
            if s > 15:
                least, b = {16: (3, 2), 17: (3, 3), 18: (11, 7)}[s]
                self.put(n - least, b)
            lens += [lens[-1] if s == 16 else 0 if s > 16 else s] * n
        self.L, self.D = canon(lens[:hlit]), canon(lens[hlit:])
        return self

    def sym(self, *ss):
        for s in ss:
            self.code(*self.L[s])
        return self


def canon(lens):
    out, code = {}, 0
    for n in range(1, 16):
        code <<= 1
        for s, l in enumerate(lens):
            if l == n:
                out[s] = (code, n)
                code += 1
    return out


def population():
    P = []

    def add(name, w, verdict, om=OM, pad=0):
        P.append((name, w.bytes() + bytes(pad), om, verdict, INCOMP if w.fixed_at else verdict))
    A = 0
    # a: a fixed block of k 9-bit literals, then a stored block: its header ends at bit (5 + k) mod 8 of a byte
    for k in range(8):
        add(f'a-align-{k}', W().fixed(0, noise(k, 7).translate(bytes(144 + i % 112 for i in range(256)))).end().stored(1, b'tail!'), A)
    # s: what follows a stored block that is not the last
    add('s-then-stored', W().stored(0, b'hi').stored(1, b'you'), A)
    add('s-empty-then-stored', W().stored(0, b'').stored(1, b'you'), A)
    add('s-then-fixed', W().stored(0, b'hi').fixed(1, b'you').end(), A)
    add('s-then-nothing', W().stored(0, b'hi'), TRUNC)
    # o: the output limit, from each of the three places that test it
    for name, w, n in (('stored', W().stored(1, noise(10)), 10), ('lit', W().fixed(1, b'0123456789').end(), 10),
                       ('copy', W().fixed(1, b'ab').copy(8, 2).end(), 10), ('second', W().stored(0, b'12345').stored(1, b'67890'), 10)):
        for om in (0, n - 1, n, n + 1):
            add(f'o-{name}-{om}', w, A if om >= n else OVER, om)
    # d: code sets that zlib's compressor does not make
    ab = {97: 2, 98: 2, 256: 2, 257: 2}
    w = W().dynamic(ab, [1]).sym(97, 257); w.code(0, 1); add('d-one-used', w.sym(98, 256), A)
    w = W().dynamic(ab, [0, 0, 0, 1]).sym(97, 98, 98, 97, 257); w.code(0, 1); add('d-one-used-4', w.sym(256), A)
    w = W().dynamic(ab, [1]).sym(97, 257); w.code(1, 1); add('d-one-missing', w, INVCODE, pad=8)
    add('d-none', W().dynamic(ab, [0]).sym(97, 98, 256), A)
    add('d-none-used', W().dynamic(ab, [0]).sym(97, 257), INVCODE, pad=8)
    add('d-one-of-2', W().dynamic(ab, [2]).sym(97, 256), INCOMP)
    add('d-two-of-2', W().dynamic(ab, [2, 2]).sym(97, 256), INCOMP)
    add('d-one-and-3', W().dynamic(ab, [1, 3]).sym(97, 256), INCOMP)
    add('d-three-of-1', W().dynamic(ab, [1, 1, 1]).sym(97, 256), OVERSUB)
    add('d-lit-one', W().dynamic({256: 1}, [0]).sym(256), A)
    w = W().dynamic({256: 1}, [0]); w.code(1, 1); add('d-lit-one-missing', w, INVCODE, pad=8)
    add('d-lit-one-of-2', W().dynamic({256: 2}, [0]).sym(256), INCOMP)
    add('d-lit-one-and-3', W().dynamic({256: 1, 97: 3}, [0]).sym(97, 256), INCOMP)
    add('d-no-end', W().dynamic({97: 1, 98: 1}, [0]).sym(97, 98), NOEOB)
    w = W(); dynamic_header(w, 257, 1, 4, {0: 1}); add('d-cl-one', w, INCOMP, pad=40)
    full = {i: 8 for i in range(226)} | {i: 9 for i in range(226, 286)}      # 226/256 + 60/512 = 1: 286 codes, complete
    d30 = [5] * 28 + [4] * 2                                                 # 28/32 + 2/16 = 1: 30 codes, complete
    add('d-286-30', W().dynamic(full, d30).sym(0, 225, 226, 255, 256), A)
    add('d-hdist-31', W().dynamic(ab, [1, 1] + [0] * 29).sym(97, 256), TOOMANY)
    add('d-hdist-32', W().dynamic(ab, [1, 1] + [0] * 30).sym(97, 256), TOOMANY)
    add('d-hlit-287', W().dynamic(ab, [1, 1], 287).sym(97, 256), TOOMANY)
    add('d-hlit-288', W().dynamic(ab, [1, 1], 288).sym(97, 256), TOOMANY)
    # r (the addendum): the repeat codes at their least and greatest counts, across the end of the first set, and up to the end of the second; 15-bit codes
    two = [2, 2]
    add('r-18-most', W().repeats(258, 2, [(18, 97), *two, (18, 138), (18, 19), *two, 1, 1]).sym(97, 98, 256), A)
    add('r-18-least', W().repeats(258, 2, [(18, 86), (18, 11), *two, (18, 138), (18, 19), *two, 1, 1]).sym(97, 98, 256), A)
    add('r-17-most', W().repeats(258, 2, [*[(17, 10)] * 9, (17, 7), *two, *[(17, 10)] * 15, (17, 7), *two, 1, 1]).sym(97, 98, 256), A)
    add('r-17-least', W().repeats(258, 2, [*[(17, 3)] * 32, 0, *two, *[(17, 3)] * 52, 0, *two, 1, 1]).sym(97, 98, 256), A)
    add('r-16-least', W().repeats(257, 2, [(18, 97), 3, (16, 3), 3, 3, 3, (18, 138), (18, 14), 3, 1, 1]).sym(97, 100, 103, 256), A)
    add('r-16-most', W().repeats(257, 2, [(18, 97), 3, (16, 6), (18, 138), (18, 14), 3, 1, 1]).sym(97, 100, 103, 256), A)
    w = W().repeats(258, 4, [(18, 97), *two, (18, 138), (18, 19), 2, (16, 5)]).sym(97, 98, 257)
    w.code(*w.D[1]); add('r-16-across', w.sym(97, 256), A)
    add('r-18-to-end', W().repeats(258, 12, [(18, 97), *two, (18, 138), (18, 19), *two, 1, (18, 11)]).sym(97, 98, 256), A)
    add('r-18-past-end', W().repeats(258, 11, [(18, 97), *two, (18, 138), (18, 19), *two, 1, (18, 11)]).sym(97, 98, 256), REPEAT)
    w = W().repeats(271, 1, [*range(1, 15), 15, (18, 138), (18, 103), 15, (17, 10), (17, 4), 1])
    add('r-15', w.sym(0, 13, 14, 1, 256), A)
    # b: the codes of the fixed sets that stand for nothing
    for d in (30, 31):
        w = W().fixed(1, b'abcabc'); fixed_lit(w, 257); w.code(d, 5); add(f'b-dist-{d}', w, INVCODE, pad=8)
    for s in (286, 287):
        w = W().fixed(1, b'abcabc'); fixed_lit(w, s); add(f'b-lit-{s}', w, BADLIT, pad=8)
    # l: each length code, with its extra bits 0 and all ones, over noise
    for l in range(29):
        w = W().stored(0, noise(300, l)).fixed(1)
        for lx in sorted({0, (1 << LEXTRA[l]) - 1}):
            w.fcopy(l, lx, 16, 300 - 257)
        add(f'l-{257 + l}', w.end(), A)
    # v: each distance code, at its largest distance (which is all of the output so far) and its smallest; f: one byte too far
    for d in range(30):
        far = DBASE[d] + (1 << DEXTRA[d]) - 1
        add(f'v-{d}', W().stored(0, noise(far, d)).fixed(1).copy(9, far).copy(11, DBASE[d]).end(), A)
        add(f'f-{d}', W().stored(0, noise(DBASE[d] - 1, d)).fixed(1).copy(9, DBASE[d]).end(), FAR)
    # c: copies that run into their own output, at each distance from 1 to 26
    for k in range(1, 27):
        add(f'c-{k}', W().stored(0, noise(k, k)).fixed(1).copy(2 * k + 3, k).end(), A)
    return P


def rows():
    return [(n, n[0], om, len(b), hashlib.sha256(b).hexdigest(), *('A' if v == 0 else f'R{v}' for v in (r, l))) for n, b, om, r, l in population()]


def main():
    d = sys.argv[1]
    os.makedirs(d, exist_ok=True)
    for n, b, *_ in population():
        open(f'{d}/{n}.bin', 'wb').write(b)
    R = rows()
    assert len({r[0] for r in R}) == len(R)
    with open(f'{d}/STREAMS.tsv', 'w') as f:
        f.writelines('\t'.join(map(str, r)) + '\n' for r in R)
    print('STREAMS', len(R), {c: sum(r[1] == c for r in R) for c in 'asodrblvfc'}, 'accept', sum(r[5] == 'A' for r in R))


if __name__ == '__main__':
    main()
