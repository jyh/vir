#!/usr/bin/env python3
"""Assembler side of S4 (PREDICTIONS-S4-DEFLATE.md).
  asm.py table LISTING TABLE          the length of every distinct non-branch text in LISTING, as clang encodes it
  asm.py image LISTING TABLE OUT.bin  the bytes of each block (P, H) at its own address; a branch from its rel32 displacement, in
                                      the fixed forms S3 states (jcc 6 bytes, jmp 5, call 5). Writes OUT.P.bin, and OUT.H.bin if
                                      the listing has a loop (DEFLATE; the router has none).
The listing is Emit.lean's. A text with a `?` (a form the printer does not know) is refused."""
import os, struct, subprocess, sys, tempfile

CC = ['o', 'no', 'b', 'ae', 'e', 'ne', 'be', 'a', 's', 'ns', 'p', 'np', 'l', 'ge', 'le', 'g']  # the SDM's condition order


def rows(p):
    L = [l.rstrip('\n').split('\t') for l in open(p, encoding='utf-8')]
    assert L[-1][0] == 'END' and int(L[-1][1]) == len(L) - 1, 'listing is cut short'
    return [(k, int(a), int(n), t, r) for k, a, n, t, r in L[:-1]]


def text_section(obj):
    """The bytes of __TEXT,__text of a 64-bit Mach-O object."""
    b = open(obj, 'rb').read()
    magic, _, _, _, ncmds = struct.unpack_from('<IiiII', b)
    assert magic == 0xfeedfacf
    o = 32
    for _ in range(ncmds):
        cmd, size = struct.unpack_from('<II', b, o)
        if cmd == 0x19:
            ns = struct.unpack_from('<I', b, o + 64)[0]
            for i in range(ns):
                s = o + 72 + 80 * i
                if b[s:s + 16].rstrip(b'\0') == b'__text':
                    n = struct.unpack_from('<Q', b, s + 40)[0]
                    return b[(q := struct.unpack_from('<I', b, s + 48)[0]):q + n]
        o += size
    raise SystemExit('no __text')


def encode(texts):
    """{text: bytes}. Each text is assembled between two labels."""
    with tempfile.TemporaryDirectory() as d:
        s, o = os.path.join(d, 'a.s'), os.path.join(d, 'a.o')
        with open(s, 'w') as f:
            f.write('.intel_syntax noprefix\n.text\n')
            for i, t in enumerate(texts):
                assert '?' not in t, ('unknown form', t)
                f.write(f'i{i}:\n  {t}\n')
            f.write(f'i{len(texts)}:\n')
        subprocess.run(['clang', '-target', 'x86_64-apple-macos13', '-c', s, '-o', o], check=True)
        b = text_section(o)
        nm = subprocess.run(['nm', '-n', o], check=True, capture_output=True, text=True).stdout.split('\n')
        at = {l.split()[2]: int(l.split()[0], 16) for l in nm if l.strip()}
        return {t: b[at[f'i{i}']:at[f'i{i + 1}']] for i, t in enumerate(texts)}


def branch(t):
    w = t.split()
    d = struct.pack('<i', int(w[-1]))
    return {'!jcc': lambda: bytes([0x0f, 0x80 + CC.index(w[1])]) + d, '!jmp': lambda: b'\xe9' + d, '!call': lambda: b'\xe8' + d}[w[0]]()


def main(a):
    R = rows(a[1])
    E = encode(sorted({t for _, _, _, t, _ in R if t[0] != '!'}))
    if a[0] == 'table':
        with open(a[2], 'w') as f:
            for t, b in E.items():
                f.write(f'{t}\t{len(b)}\n')
        print('texts', len(E), 'lengths', sorted({len(b) for b in E.values()}))
        return 0
    T = dict(l.rstrip('\n').split('\t') for l in open(a[2]))
    for k in ('P', 'H'):
        B = [r for r in R if r[0] == k]
        if not B and k == 'H':
            continue
        start, img = B[0][1], bytearray()
        for _, addr, n, t, _ in B:
            b = branch(t) if t[0] == '!' else E[t]
            assert t[0] == '!' or int(T[t]) == len(b), ('the table is not this assembler\'s', t)
            assert addr == start + len(img) and n == len(b), ('address or length', hex(addr), n, len(b), t)
            img += b
        open(f'{a[3]}.{k}.bin', 'wb').write(img)
        print(k, 'start', hex(start), 'instructions', len(B), 'bytes', len(img))
    return 0


sys.exit(main(sys.argv[1:]))
