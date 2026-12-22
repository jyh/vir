#!/usr/bin/env python3
"""cjson_spec.py (row 919, PREDICTIONS-CJSON-SPEC): what cJSON_Minify v1.7.10 leaves in its buffer, as a function of the bytes it is given: the Python mirror of
Brownfield/CjsonSpec.lean, checked against the C before the Lean is written.

`mini(mode, s)` reads the string once, one byte for each step, in one of six modes (top, line comment, block comment, its last byte, string, the byte behind a backslash). It gives
the bytes that are kept, or None where the string literal or the block comment is not closed: there the C reads behind the buffer (CVE-2019-11834 and its like).
`region(s, out)` is the buffer of len(s) + 1 bytes after the call: out, a NUL, and behind it what was there before.

usage (from brownfield/):
  python3 -I tools/cjson_spec.py native BUILD_DIR OUT   run the C (v1.7.10, clang -O0, ASan) on `long_cases()` and write OUT, a new file
  python3 -I tools/cjson_spec.py check                  the mirror against both native tables, then six wrong mirrors; exit 0 iff all is as pinned
  python3 -I tools/cjson_spec.py lean OUT [--red]       write the Lean file, a new file, its examples from the two tables (--red: one byte of one right side changed)
The native tables: object-NEXT887/diff888/cjson.native.txt (row 888: all 11,111 strings of at most 4 bytes over 10 bytes) and object-NEXT887/spec919/long.native.txt (this row)."""
import concurrent.futures, importlib.util, os, random, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
N887 = os.path.join(ROOT, 'object-NEXT887')
SHORT, LONG = os.path.join(N887, 'diff888', 'cjson.native.txt'), os.path.join(N887, 'spec919', 'long.native.txt')
WHITE = (32, 9, 13, 10)
TOP, LINE, BLOCK, CLOSE, STR, ESC = range(6)


def mini(s, wrong=None):
    """the kept bytes, or None. One pass; `wrong` names one of the six wrong mirrors"""
    m, out = TOP, []
    for i, c in enumerate(s):
        nxt = s[i + 1] if i + 1 < len(s) else None
        if m == TOP:
            if c in WHITE and not (wrong == 'M3' and c == 13):
                pass
            elif c == 47 and nxt == 47:
                m = LINE
            elif c == 47 and nxt == 42:
                m = BLOCK if wrong != 'M1' else -1
            else:
                out.append(c)
                m = STR if c == 34 else TOP
        elif m == -1:                       # M1: the star that opens the comment cannot close it
            m = BLOCK
        elif m == LINE:
            m = TOP if c == 10 else LINE
        elif m == BLOCK:
            m = CLOSE if c == 42 and nxt == 47 else BLOCK
        elif m == CLOSE:
            m = TOP
        elif m == STR:
            out.append(c)
            m = TOP if c == 34 else ESC if c == 92 and wrong != 'M2' else STR
        else:
            out.append(c)
            m = STR
    if m in (STR, ESC):
        return out if wrong == 'M4' else None
    if m in (BLOCK, CLOSE, -1):
        return out if wrong == 'M5' else None
    return out


def region(s, out, wrong=None):
    old = list(s) + [0]
    tail = old[len(out) + 1:]
    return out + [0] + ([0] * len(tail) if wrong == 'M6' else tail)


def says(s, wrong=None):
    out = mini(s, wrong)
    return None if out is None else bytes(region(s, out, wrong))


def table(path):
    """[(input, the buffer after the call or None, the line's outcome)]"""
    rows = []
    for l in open(path, encoding='utf-8').read().splitlines():
        a, b = l.split(' -> ')
        s = b'' if a == '-' else bytes.fromhex(a)
        if b.startswith('OK '):
            rows.append((s, bytes.fromhex(b[3:]), b))
        elif b.startswith('ASAN:heap-buffer-overflow READ at '):
            rows.append((s, None, b))
        else:
            sys.exit(f'an outcome that is neither a buffer nor a read behind it: {l}')
    return rows


def long_cases():
    """each byte alone, each byte in a string, nine by name, and 1,500 put together from pieces (5 to 40 bytes)"""
    named = [b'{"a" : 1}', b'/*/', b'/*/x', b'"\\""', b'a//b\nc', b'a/* b */c', b'"a // b"', b'[ 1, /* two */ 2 ] // end', b'{ "k\\\\" : "/*" }']
    pieces = [b'"ab"', b'"a b"', b'"\\""', b'"\\\\"', b'"/*"', b'"//"', b'"', b'\\', b'/* x */', b'/**/', b'/*/', b'/*', b'*/', b'//', b'// y\n', b'\n', b'\r\n', b' ', b'\t', b'/', b'*',
              b'a', b'\xe9', b'{', b'}', b':', b',', b'1']
    r, out = random.Random(919), []
    while len(out) < 1500:
        s = b''.join(r.choice(pieces) for _ in range(r.randrange(2, 14)))
        if 5 <= len(s) <= 40:
            out.append(s)
    L = [bytes([c]) for c in range(1, 256)] + [bytes([34, c, 34]) for c in range(1, 256)] + named + out
    return list(dict.fromkeys(L))


def native(build, out):
    spec = importlib.util.spec_from_file_location('run888', os.path.join(N887, 'diff888', 'run_native_888.py'))
    N = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(N)
    exe = os.path.join(build, 'minify919')
    subprocess.run(['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer', '-DRET=void', '-o', exe, os.path.join(N.NAT, 'drive_minify_hex.c'),
                    os.path.join(N.OBJ, 'cjson_minify_v1710.c')], check=True)
    X = long_cases()
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        res = list(pool.map(lambda b: N.outcome(exe, b), X))
    res = [N.outcome(exe, b, bound=30) if r == 'HANG' else r for b, r in zip(X, res)]
    odd = [(b.hex(), r) for b, r in zip(X, res) if not r.startswith(('OK ', 'ASAN:heap-buffer-overflow READ at '))]
    print(f'cases {len(X)}; neither a buffer nor a read behind it: {len(odd)}', odd[:3])
    if odd:
        return 1
    with open(out, 'x', encoding='utf-8') as f:
        f.write(''.join(f'{b.hex()} -> {r}\n' for b, r in zip(X, res)))
    return 0


def behind(line):
    """how far behind the buffer the C read: 0 is the first byte that is not in it"""
    w = line.split()
    return int(w[3]) - int(w[6].split('-')[0])


WRONG = {   # each wrong mirror, and the only inputs on which it may differ
    'M1': ('the star of `/*` cannot close the comment', lambda s, b, l: b'/*/' in s),
    'M2': ('a backslash in a string is a plain byte', lambda s, b, l: b'"' in s and b'\\' in s),
    'M3': ('a carriage return is kept', lambda s, b, l: b'\r' in s),
    'M4': ('a string that is not closed ends with the input', lambda s, b, l: b is None and behind(l) == 0),
    'M5': ('a block comment that is not closed ends with the input', lambda s, b, l: b is None and behind(l) == 1),
    'M6': ('the bytes behind the new NUL are cleared', lambda s, b, l: b is not None and len(mini(s)) < len(s))}


def check():
    ok = True
    for name, path, some, none in (('row 888', SHORT, 7671, 3440), ('row 919', LONG, None, None)):
        T = table(path)
        bad = [s.hex() for s, b, _ in T if says(s) != b]
        n = sum(b is not None for _, b, _ in T)
        print(f'{name}: {len(T)} inputs, the mirror is the C on {len(T) - len(bad)}; kept {n}, not closed {len(T) - n}', bad[:4])
        ok &= not bad and 0 < n < len(T) and (some is None or (n, len(T) - n) == (some, none))
        for w, (what, where) in WRONG.items():
            D = [(s, b, l) for s, b, l in T if says(s, w) != b]
            out = sum(not where(*x) for x in D)
            exact = '' if w not in ('M4', 'M5') else f'; of the {sum(where(*x) for x in T)} with that read'
            print(f'  {w} ({what}): differs on {len(D)}{exact}, outside its inputs {out}')
            ok &= bool(D) and not out and (w not in ('M4', 'M5') or len(D) == sum(where(*x) for x in T))
    print('CJSON-SPEC-CHECK-END', 'ok' if ok else 'NOT as pinned')
    return 0 if ok else 1


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['native'] and len(a) == 3:
        sys.exit(native(a[1], a[2]))
    if a == ['check']:
        sys.exit(check())
    sys.exit(__doc__)
