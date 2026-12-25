#!/usr/bin/env python3
"""cjson_spec.py (row 919, PREDICTIONS-CJSON-SPEC): what cJSON_Minify v1.7.10 leaves in its buffer, as a function of the bytes it is given: the Python mirror of
Brownfield/CjsonSpec.lean, checked against the C before the Lean is written.

`mini(mode, s)` reads the string once, one byte for each step, in one of six modes (top, line comment, block comment, its last byte, string, the byte behind a backslash). It gives
the bytes that are kept, or None where the string literal or the block comment is not closed: there the C reads behind the buffer (CVE-2019-11834, a string; CVE-2019-11835, a comment).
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


LEAN = r"""/-
  GENERATED by tools/cjson_spec.py (row 919, PREDICTIONS-CJSON-SPEC). Do not edit; regenerate.
  What cJSON_Minify v1.7.10 leaves in its buffer, as a function of the bytes of the string it is given. The Python mirror that it was written from is the C, clang -O0 with ASan, on
  every string of at most 4 bytes over 10 bytes (11,111) and on 2,013 longer ones. Each `example` below is one of those inputs, and its right side is the C's own output.
-/
namespace Brownfield.CJM

/-- Where the C is in the text: outside of all, in a `//` comment, in a block comment, at the block comment's last byte, in a string, at the byte behind a string's backslash. -/
inductive Md | top | line | block | close | str | esc

/-- The bytes that are kept, reading once from left to right. `none`: the text ends in a block comment or in a string, and there the C reads behind its buffer.
    The block comment is searched from its own `*` on, so `/*/` is a whole comment, as in the C. -/
def mini : List Nat → Md → Option (List Nat)
  | [], .top => some []
  | [], .line => some []
  | [], .block => none
  | [], .close => none
  | [], .str => none
  | [], .esc => none
  | c :: s, .top =>
    if c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10 then mini s .top
    else if c = 47 ∧ s.head? = some 47 then mini s .line
    else if c = 47 ∧ s.head? = some 42 then mini s .block
    else if c = 34 then (mini s .str).map (c :: ·)
    else (mini s .top).map (c :: ·)
  | c :: s, .line => if c = 10 then mini s .top else mini s .line
  | c :: s, .block => if c = 42 ∧ s.head? = some 47 then mini s .close else mini s .block
  | _ :: s, .close => mini s .top
  | c :: s, .str =>
    if c = 34 then (mini s .top).map (c :: ·)
    else if c = 92 then (mini s .esc).map (c :: ·)
    else (mini s .str).map (c :: ·)
  | c :: s, .esc => (mini s .str).map (c :: ·)

/-- The kept bytes of a whole string. -/
def minify (s : List Nat) : Option (List Nat) := mini s .top

/-- The buffer of |s| + 1 bytes after the call: the kept bytes, a NUL, and behind it what was there before (the C works in place and clears nothing). -/
def region (s out : List Nat) : List Nat := out ++ 0 :: (s ++ [0]).drop (out.length + 1)

def buffer (s : List Nat) : Option (List Nat) := (minify s).map (region s)

/-- No more is kept than was read, from any place on: the write index never passes the read index. -/
theorem mini_length : ∀ (s : List Nat) (m : Md) (o : List Nat), mini s m = some o → o.length ≤ s.length
  | [], m, o, h => by cases m <;> simp_all [mini]
  | c :: s, m, o, h => by
    have keep : ∀ m', (mini s m').map (c :: ·) = some o → o.length ≤ (c :: s).length := by
      intro m' h'
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.mp h'
      exact Nat.succ_le_succ (mini_length s m' o' h1)
    have drop : ∀ m', mini s m' = some o → o.length ≤ (c :: s).length := fun m' h' => Nat.le_succ_of_le (mini_length s m' o h')
    cases m <;> simp only [mini] at h <;> (repeat' split at h) <;> first | exact keep _ h | exact drop _ h

/-- The buffer keeps its length. -/
theorem region_length {s out : List Nat} (h : minify s = some out) : (region s out).length = s.length + 1 := by
  have := mini_length s .top out h
  simp only [region, List.length_append, List.length_cons, List.length_drop, List.length_nil]
  omega

/-! ## The C's own outputs -/
@EX@
end Brownfield.CJM

#print axioms Brownfield.CJM.mini_length
#print axioms Brownfield.CJM.region_length
"""
SHOWN = [b'', b'"', b'"\\', b'/*', b'/*/', b'"\\""', b'\ra', b'//a', b'{"a" : 1}', b'/*/x', b'a//b\nc', b'a/* b */c', b'"a // b"', b'"\xff"', b'[ 1, /* two */ 2 ] // end', b'{ "k\\\\" : "/*" }']
RED = b'{"a" : 1}'                          # --red: the last byte behind the new NUL, one less


def lean(out, red):
    T = {s: b for path in (LONG, SHORT) for s, b, _ in table(path)}
    ex = ''
    for s in SHOWN:
        b = T[s]
        if red and s == RED:
            assert b[-2] == 125 and b[-1] == 0
            b = b[:-2] + bytes([124, 0])
        ex += f"\n-- {ascii(s.decode('latin-1'))}\nexample : buffer {list(s)} = {'none' if b is None else 'some ' + str(list(b))} := by decide +kernel\n"
    text = LEAN.lstrip('\n').replace('@EX@', ex)
    if red:
        text = text.replace('Do not edit; regenerate.', 'A CONTROL (--red): one byte of one right side is changed, and that example must fail. Do not edit; regenerate.')
    with open(out, 'x', encoding='utf-8') as f:
        f.write(text)
    k = [i + 1 for i, l in enumerate(text.split('\n')) if l.startswith(f'example : buffer {list(RED)} ')]
    print(f"{out}: {text.count(chr(10))} lines, {len(SHOWN)} examples ({sum(T[s] is None for s in SHOWN)} none); the example of {RED!r} is on line {k}, `decide` at column {text.split(chr(10))[k[0] - 1].index('decide')}")
    return 0


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['native'] and len(a) == 3:
        sys.exit(native(a[1], a[2]))
    if a == ['check']:
        sys.exit(check())
    if a[:1] == ['lean'] and a[2:] in ([], ['--red']):
        sys.exit(lean(a[1], a[2:] == ['--red']))
    sys.exit(__doc__)
