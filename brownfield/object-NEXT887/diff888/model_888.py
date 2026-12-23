"""STATUS-vir row 888: a Python transcription of cJSON_Minify v1.7.10 (object-NEXT887/obj/cjson_minify_v1710.c, :2633-2701),
used ONLY to derive the pinned predictions' counts before the native or T side runs. It is a third reading, not an oracle:
where it disagrees with the native table, the native table wins and the disagreement is a finding about this transcription.

Each read and write is bounds-checked against the region of n = len(input) + 1 bytes; the first out-of-range access ends the
run as ASan would report it (a READ or WRITE at that offset). C's `&&` short-circuits, and so does Python's `and`, so the reads
happen in the C's order.

usage: python3 -I model_888.py [--table OUT]   (prints the outcome counts; --table writes one line per case, the native form)
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('cases_888', os.path.join(HERE, 'cases_888.py'))
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)


class Fault(Exception):
    pass


def minify(inp):
    H = list(inp) + [0]
    n = len(H)

    def rd(i):
        if not 0 <= i < n:
            raise Fault('READ', i)
        return H[i]

    def wr(i, v):
        if not 0 <= i < n:
            raise Fault('WRITE', i)
        H[i] = v

    j = w = 0
    try:
        while rd(j):
            if rd(j) == 0x20 or rd(j) == 0x09 or rd(j) == 0x0d or rd(j) == 0x0a:
                j += 1
            elif rd(j) == 0x2f and rd(j + 1) == 0x2f:
                while rd(j) and rd(j) != 0x0a:
                    j += 1
            elif rd(j) == 0x2f and rd(j + 1) == 0x2a:
                while rd(j) and not (rd(j) == 0x2a and rd(j + 1) == 0x2f):
                    j += 1
                j += 2
            elif rd(j) == 0x22:
                wr(w, rd(j)); w += 1; j += 1
                while rd(j) and rd(j) != 0x22:
                    if rd(j) == 0x5c:
                        wr(w, rd(j)); w += 1; j += 1
                    wr(w, rd(j)); w += 1; j += 1
                wr(w, rd(j)); w += 1; j += 1
            else:
                wr(w, rd(j)); w += 1; j += 1
        wr(w, 0)
    except Fault as e:
        kind, off = e.args
        return 'ASAN:heap-buffer-overflow %s at %d of a %d-byte region' % (kind, off, n)
    return 'OK ' + bytes(H).hex()


def main(argv):
    out = None
    if argv[:1] == ['--table']:
        out = open(argv[1], 'x', encoding='utf-8')
    tally = {}
    for b in C.cases():
        r = minify(b)
        key = r.split(' at ')[0] if r.startswith('ASAN') else 'OK'
        if r.startswith('ASAN'):
            off, n = int(r.split(' at ')[1].split()[0]), len(b) + 1
            key += ' offset=n+%d' % (off - n)
        tally[key] = tally.get(key, 0) + 1
        if out:
            out.write('%s -> %s\n' % (C.hexof(b), r))
    print('model_888: cases %d (cases_888.size() %d)' % (sum(tally.values()), C.size()))
    for k in sorted(tally):
        print('  %-48s %d' % (k, tally[k]))
    for label, b in (('string ending in a backslash', b'"\\'), ('unterminated /*', b'/*'), ('control {"a" : 1}', b'{"a" : 1}'),
                     ('empty string', b'')):
        print('  %-30s %s -> %s' % (label, C.hexof(b), minify(b)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
