#!/usr/bin/env python3
"""tools/cares_enc_check.py — STATUS-vir row 709 step 4 (PREDICTIONS-CARES-VALUE-2 design check, no Lean; usage: cares_enc_check.py <this tools dir>): the Lean spec `lab`/`enc`, transcribed, against
cares_xm_native.model (the writer's model, scored against native in row 708) on cares_native's population, in p2's room."""
import sys
sys.path.insert(0, sys.argv[1])
import cares_native as CN  # noqa: E402
import cares_xm_native as X  # noqa: E402


def lab(s):
    if not s:
        return [], []
    if len(s) == 1:
        return ([], s) if s[0] == 46 else (s, [])
    b, c, r = s[0], s[1], s[2:]
    if b == 46:
        return [], s
    if b == 92:
        l, rest = lab(r)
        return [c] + l, rest
    l, rest = lab(s[1:])
    return [b] + l, rest


def encW(s):
    if not s:
        return [0], True
    if s[0] == 46:
        return [], False
    l, rest = lab(s)
    if len(l) > 63:
        return [], False
    o, ok = encW(rest[1:])
    return [len(l)] + l + o, ok


def enc(s):
    return encW([] if s == [46] else s)


def main():
    pop = CN.names()
    bad = 0
    nfail = 0
    for nm in pop:
        out, ok = enc(nm)
        mo = X.model(nm, CN.size_p2(nm))
        if mo[0] != 'DONE':
            bad += 1
            print('MODEL FAULT', nm, mo)
            continue
        ret, buf = mo[1], mo[2]
        exp_ret = len(out) if ok else -1
        nfail += 0 if ok else 1
        wrote_ok = buf[:len(out)] == out and all(b == X.FILL for b in buf[len(out):])
        if ret != exp_ret or not wrote_ok:
            bad += 1
            if bad <= 5:
                print('DIFFER', nm, (out, ok), mo)
    print('population %d; enc fails (-1) on %d; disagreements with the model: %d' % (len(pop), nfail, bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
