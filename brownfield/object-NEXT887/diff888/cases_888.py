"""STATUS-vir row 888: the population for cJSON_Minify's differential, shared by the model, the native runner and the T
comparator (each loads this file by path).

Every string of length 0 to 4 over ALPHA, in itertools.product order, length by length. ALPHA is the minifier's alphabet: the
four whitespace bytes it skips, '/' and '*' (both comment forms and their ends), '"' and '\\' (the string branch and its
escape), one ordinary letter, and one byte >= 128 (T holds an i8 as 0..255 and C's `char` is signed here, so `*json == ' '`
reads through a sign extension). No NUL: the caller passes a C string, copied into a heap region of EXACTLY strlen + 1 bytes
(the row 887 driver's form), so the region's last cell is its only 0.
"""
import itertools

ALPHA = (0x20, 0x09, 0x0d, 0x0a, 0x2f, 0x2a, 0x22, 0x5c, 0x61, 0xe9)
MAXLEN = 4


def cases():
    for k in range(MAXLEN + 1):
        for t in itertools.product(ALPHA, repeat=k):
            yield bytes(t)


def size():
    return sum(len(ALPHA) ** k for k in range(MAXLEN + 1))


def hexof(b):
    return b.hex() if b else '-'


def unhex(h):
    return b'' if h == '-' else bytes.fromhex(h)
