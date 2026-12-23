"""STATUS-vir row 890: a line-by-line Python transcription of musl inet_pton v1.1.7 at row 887's stand-ins S1..S6
(object-NEXT887/obj/musl_inet_pton_v117__S6.c), the pin-time MODEL: it predicts each case's outcome before either side runs.
  outcome(af, s, a0len) -> (kind, ret, a0, need_v4)
    kind 'OK': the call returns ret (a C int), a0 holds the bytes after the call (FILL where never written);
    kind 'WRITE ip': the first out-of-range store, at ELEMENT ret of the local `uint16_t ip[8]` (C's UB; ASan's
      stack-buffer-overflow); a0 is None.
    need_v4: the case reached `need_v4=1`, the path S6 DROPS (v1.1.7 recurses there): such cases are NOT in the population.
  The af values are this box's: AF_INET 2, AF_INET6 30 (macOS <sys/socket.h>; the IR compares with these constants).
usage: python3 -I model_890.py                 (prints the population's outcome tally and each mutant's predicted reds)
       python3 -I model_890.py --emit PATH     (writes the PREDICTED native table, run_native_890.py's line format)"""
import importlib.util
import os
import sys

AF_INET, AF_INET6 = 2, 30
FILL = 0xAA   # the driver's (and T's) value in every a0 byte before the call


def outcome(af, s, a0len, fix=False, shr0=False):
    """fix: v1.1.8's two hunks on S6 (the mutant FIX6: `ip[i&7]` at both stores, and `if (i==7) return 0;` after the '::'
    branch's end-of-string test); shr0: the mutant SHR0 (`ip[j]>>8` written as `ip[j]>>0`, so a0's even bytes take ip[j]'s
    LOW byte). Both default off: the object S6."""
    S = bytes(s) + b'\0'
    a = [FILL] * a0len
    if af == AF_INET:
        p = 0
        for i in range(4):
            v = j = 0
            while j < 3 and ((S[p + j] - 0x30) & 0xFFFFFFFF) < 10:
                v = 10 * v + S[p + j] - 0x30
                j += 1
            if j == 0 or (j > 1 and S[p] == 0x30) or v > 255:
                return ('OK', 0, a, False)
            a[i] = v & 0xFF
            if S[p + j] == 0 and i == 3:
                return ('OK', 1, a, False)
            if S[p + j] != 0x2E:
                return ('OK', 0, a, False)
            p += j + 1
        return ('OK', 0, a, False)
    elif af != AF_INET6:
        return ('OK', -1, a, False)
    p = 0
    if S[0] == 0x3A:
        p = 1
        if S[1] != 0x3A:
            return ('OK', 0, a, False)
    ip = [None] * 8
    brk, need_v4, i = -1, False, 0
    while True:
        if S[p] == 0x3A and brk < 0:
            brk = i
            if fix:
                i_ = i & 7
            elif not 0 <= i < 8:
                return ('WRITE ip', i, None, False)
            else:
                i_ = i
            ip[i_] = 0
            p += 1
            if S[p] == 0:
                break
            if fix and i == 7:
                return ('OK', 0, a, False)
            i += 1
            continue
        v = j = 0
        while j < 4:
            c = S[p + j]
            if ((c - 0x30) & 0xFFFFFFFF) < 10:
                d = c - 0x30
            elif (((c | 32) - 0x61) & 0xFFFFFFFF) < 6:
                d = (c | 32) - 0x61 + 10
            else:
                break
            v = 16 * v + d
            j += 1
        if j == 0:
            return ('OK', 0, a, False)
        if fix:
            ip[i & 7] = v & 0xFFFF
        elif not 0 <= i < 8:
            return ('WRITE ip', i, None, False)
        else:
            ip[i] = v & 0xFFFF
        if S[p + j] == 0 and (brk >= 0 or i == 7):
            break
        if i == 7:
            return ('OK', 0, a, False)
        if S[p + j] != 0x3A:
            if S[p + j] != 0x2E or (i < 6 and brk < 0):
                return ('OK', 0, a, False)
            need_v4 = True
            i += 1
            break
        p += j + 1
        i += 1
    if brk >= 0:
        for j in range(i - brk, -1, -1):
            ip[brk + 7 - i + j] = ip[brk + j]
        for j in range(0, 7 - i):
            ip[brk + j] = 0
    if not need_v4 and None in ip:
        raise AssertionError('model: an ip element read before any write off the need_v4 path: %r %r' % (af, s))
    for j in range(8):
        a[2 * j] = None if ip[j] is None else (ip[j] & 0xFF if shr0 else ip[j] >> 8)
        a[2 * j + 1] = None if ip[j] is None else ip[j] & 0xFF
    return ('OK', 1, a, need_v4)


def line(af, s, a0len, hexof):
    """the case's line as run_native_890.py writes it, PREDICTED: the stack form for a WRITE at element e is byte 2e of 16"""
    k, r, a, _ = outcome(af, s, a0len)
    if k == 'OK':
        return '%d %s -> OK %d %s' % (af, hexof(s), r, ''.join('%02x' % b for b in a))
    return "%d %s -> ASAN:stack-buffer-overflow WRITE at %d of a 16-byte 'ip'" % (af, hexof(s), 2 * r)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    spec = importlib.util.spec_from_file_location('cases_890', os.path.join(here, 'cases_890.py'))
    C = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(C)
    if sys.argv[1:2] == ['--emit']:
        with open(sys.argv[2], 'x', encoding='utf-8') as f:
            for af, s in C.cases():
                f.write(line(af, s, C.a0len(af), C.hexof) + '\n')
        print('model_890: predicted table written, %d lines' % C.size())
        return
    tally = {}
    for af, s in C.cases():
        k, r, _, _ = outcome(af, s, C.a0len(af))
        key = '%-9s af=%-2d %s' % (k, af, ('ret=%d' % r) if k == 'OK' else ('element=%d' % r))
        tally[key] = tally.get(key, 0) + 1
    print('model_890: population %d (cases_890), excluded need_v4 %d of %d candidates' % (
        sum(tally.values()), C.excluded(), C.candidates()))
    for k in sorted(tally):
        print('  %-36s %d' % (k, tally[k]))
    for name, kw in (('FIX6', dict(fix=True)), ('SHR0', dict(shr0=True))):
        diff, how = 0, {}
        for af, s in C.cases():
            base = outcome(af, s, C.a0len(af))[:3]
            mut = outcome(af, s, C.a0len(af), **kw)[:3]
            if base != mut:
                diff += 1
                h = '%s %s -> %s %s' % (base[0], base[1], mut[0], mut[1])
                how[h] = how.get(h, 0) + 1
        print('mutant %s: the model predicts it differs from S6 on %d cases: %s' % (
            name, diff, '; '.join('%s x%d' % kv for kv in sorted(how.items()))))


if __name__ == '__main__':
    main()
