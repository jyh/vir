#!/usr/bin/env python3
"""wrap_predict.py: the counts that PREDICTIONS-WRAPPER addendum 6 pins for the wrapper as bytes (WR6) and its controls, derived from the 693 inputs
of crc_test.py by modelling what each changed wrapper leaves in the cells, before any byte of the wrapper exists. Prints one line per control.
  WX1 (rdx := len - 1 after ENV's length word): len 0 never stops copying (a signal); len >= 1 gives crc32(buf[:-1] + b'\\0'), since the tail's zero
      cell lands at index len - 1 and ENV still says len.
  WX2 (movsx): every use of a loaded byte in the term is `xor` then `and 255` (TL_crc32_cv.lean: 9 `.zext .p8_64`, 10 `.bin .and .w64`), so the high
      bits of a sign-extended cell never reach the answer: zlib's value on every run.
  WX3 (r12 from [r14 + 8]): the value is zlib's on every run; r12 is not the caller's on every run.
  WX4 (buf at w + 4504, the cells' first byte): cell k is written over bytes 8k to 8k+7 of buf before byte k is read, so cell 0 is byte 0 and every
      later cell is 0: crc32(buf[:1] + bytes(len - 1)); the caller's buffer is left as buf[:1] + zeros."""
import os, sys, zlib

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import crc_test as C


def wx4_cells(b):
    m = bytearray(b) + bytearray(8 * (len(b) + 1))
    v = []
    for k in range(len(b)):
        v.append(m[k])
        m[8 * k:8 * k + 8] = v[k].to_bytes(8, 'little')
    m[8 * len(b):8 * len(b) + 8] = bytes(8)
    return bytes(v), bytes(m[:len(b)])


def main():
    J = C.jobs()
    n0 = sum(len(b) == 0 for _, _, b in J)
    w1 = sum(len(b) > 0 and zlib.crc32(b[:-1] + b'\0', c) != zlib.crc32(b, c) for _, c, b in J)
    r1 = sum(len(b) > 0 and zlib.crc32(b[:-1] + b'\0', c) == zlib.crc32(b, c) for _, c, b in J)
    hi = sum(any(x > 127 for x in b) for _, _, b in J)
    w4 = sum(zlib.crc32(wx4_cells(b)[0], c) != zlib.crc32(b, c) for _, c, b in J)
    m4 = sum(wx4_cells(b)[1] != b for _, _, b in J)
    k = all(wx4_cells(b)[0] == b[:1] + bytes(max(0, len(b) - 1)) and wx4_cells(b)[1] == b[:1] + bytes(max(0, len(b) - 1)) for _, _, b in J)
    print(f'runs {len(J)}; length 0: {n0}; with a byte above 127: {hi}')
    print(f'WX1: a signal on the {n0} runs of length 0; of the {len(J) - n0} others, crc32(buf[:-1] + 0) on all, which is not zlib\'s on {w1} and is on {r1}')
    print(f'WX2: zlib\'s value on {len(J)} of {len(J)} (the {hi} runs with a byte above 127 included)')
    print(f'WX3: zlib\'s value on {len(J)} of {len(J)}; r12 not the caller\'s on {len(J)} of {len(J)}')
    print(f'WX4: crc32(buf[:1] + zeros) on all {len(J)}, not zlib\'s on {w4}; the caller\'s buffer changed on {m4}; the closed form holds for every run: {k}')


main()
