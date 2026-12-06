#!/usr/bin/env python3
"""cares_whole_spec.py — STATUS-vir row 791: the VALUE of the whole of c-ares ares_create_query 1.12.0 (the W twin), as a Python
mirror checked against the native C, and the Lean definition written FROM it. No proof.

usage: python3 -I tools/cares_whole_spec.py OUTDIR            (from brownfield/; OUTDIR must not exist: the native binary goes there)
       python3 -I tools/cares_whole_spec.py OUTDIR --lean FILE (also writes the Lean spec, with examples drawn from the population)

THE SPEC (a case's result is what the native driver prints: the return code, *buflenp, whether *bufp is non-NULL, the buffer):
- the name's bytes s (before its NUL) are encoded by `enc` (Brownfield/GreenCaresV2.lean, over `lab` in GreenCaresV1.lean), the
  writer's spec, transcribed below line for line: `enc s = (bytes, ok)`;
- on ok, the buffer is the header (QID; byte 2 = QUERY's opcode 0 << 3 | the RD bit, rd != 0; QDCOUNT 1; ARCOUNT 1 iff
  max_udp_size != 0), then enc's bytes, then the question's type and class, then, iff max_udp_size != 0, the OPT record (a zero
  root, type 41, class max_udp_size, six zero bytes): the DNS_*_SET macros of the W twin, :114-:124, each 16-bit field big-endian;
- the return is 0 with *buflenp the buffer's length and *bufp set, unless enc fails or that length exceeds
  MAXCDNAME + HFIXEDSZ + QFIXEDSZ (+ EDNSFIXEDSZ when max_udp_size != 0) = 255 + 12 + 4 (+ 11): then ARES_EBADNAME (8),
  *buflenp 0 and *bufp NULL, as set at entry (:137-:138).
The population is cares_native.names() x max_udp_size {0, 1280} x rd {0, 1}, id 0x1234, class 1, type 1: the acceptance's
(cares_whole_interp.py), its native side reused BY PATH; plus six BOUNDARY names (bound_names: encodings of 254-257 bytes), since
the acceptance's names never reach the 255-byte check. Three planted mutants must each disagree somewhere, and the cases that
exercise each are counted from the population first (a mutant with no such case is BLIND, printed so).
LIMITS: the spec is over Nat fields (type, class, max_udp_size >= 0, as the population's are); the allocator's NULL (ENOMEM) is
outside it (route H); native arm64 -O0 ASan.
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EBADNAME, T_OPT, MAXCDNAME, HFIXEDSZ, QFIXEDSZ, EDNSFIXEDSZ = 8, 41, 255, 12, 4, 11
QID, CLASS, TYPE = 0x1234, 1, 1


def load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


# ---- the writer's spec, transcribed from Brownfield/GreenCaresV1.lean `lab` and GreenCaresV2.lean `encW`, `enc`
def lab(s):
    if not s:
        return [], []
    if len(s) == 1:
        return ([], s) if s[0] == 46 else (s, [])
    b, c, r = s[0], s[1], s[2:]
    if b == 46:
        return [], s
    if b == 92:
        l, t = lab(r)
        return [c] + l, t
    l, t = lab(s[1:])
    return [b] + l, t


def encW(s):
    if not s:
        return [0], True
    if s[0] == 46:
        return [], False
    l, t = lab(s)
    if 63 < len(l):
        return [], False
    e, ok = encW(t[1:])
    return [len(l)] + l + e, ok


def enc(s):
    return encW([] if s == [46] else s)


def be16(v):
    return [(v >> 8) & 0xff, v & 0xff]


def query(s, qid, rd, typ, cls, udp, mut=None):
    """(rc, *buflenp, *bufp non-NULL, buffer bytes)"""
    e, ok = enc(s)
    rdbit = (2 if mut == 'M1' else 1) if rd else 0
    arc = 1 if (udp and mut != 'M2') else 0
    buf = be16(qid) + [(0 << 3) | rdbit, 0] + be16(1) + be16(0) + be16(0) + be16(arc) + e + be16(typ) + be16(cls)
    if udp:
        buf += [0] + be16(T_OPT) + be16(udp) + [0] * 6
    bound = MAXCDNAME + HFIXEDSZ + QFIXEDSZ + (EDNSFIXEDSZ if udp else 0) - (1 if mut == 'M3' else 0)
    if not ok or len(buf) > bound:
        return EBADNAME, 0, 0, []
    return 0, len(buf), 1, buf


def bound_names():
    """Names whose encoding is 254..257 bytes long (labels of 'a', 63 at most), and two with an escape (`\\.` is one label byte
    from two name bytes): the 255-byte check (:234) sits between 255 and 256. cares_native's population never reaches it."""
    out = []
    for E, esc in ((254, False), (255, False), (256, False), (257, False), (255, True), (256, True)):
        rest, labels = E - 1, []
        while rest > 0:
            labels.append(min(63, rest - 1))
            rest -= labels[-1] + 1
        name = []
        for k, ln in enumerate(labels):
            body = [97] * ln
            if esc and k == 0:
                body = [92, 46] + [97] * (ln - 1)
            name += ([46] if k else []) + body
        if rest != 0 or len(enc(name)[0]) != E:
            raise SystemExit('bound_names: %d is not reached exactly (%d)' % (E, len(enc(name)[0])))
        out.append(name)
    return out


def cases(pop):
    for nm in pop:
        s = [b & 0xff for b in nm]
        for udp in (0, 1280):
            for rd in (0, 1):
                yield s, udp, rd


def as_native(r):
    rc, bl, nn, buf = r
    return [str(rc), str(bl), str(nn), ''.join('%02x' % b for b in buf)]


LEAN_HEAD = '''/-
  GENERATED by tools/cares_whole_spec.py (STATUS-vir row 791). Do not edit; regenerate.
  The VALUE of the whole of c-ares ares_create_query 1.12.0 (the W twin), over the writer's spec `enc`: (return code, *buflenp,
  *bufp's tag, the buffer). The Python mirror it was written from agrees with the native C on every case it was run on
  (cares_native's names and six names around the 255-byte check, x max_udp_size {0, 1280} x rd {0, 1}); each `example`
  below is one of those cases, its right side the native C's own output.
-/
import Brownfield.GreenCaresV2

namespace Brownfield.CWS
open Brownfield.CS (enc encW lab)

/-- A 16-bit field, big-endian (DNS__SET16BIT). -/
def be16 (v : Nat) : List Nat := [v / 256 % 256, v % 256]

/-- The buffer: header (QID; opcode 0 and the RD bit; QDCOUNT 1; ARCOUNT 1 iff max_udp_size ≠ 0), the encoded name, the type
  and class, and the OPT record iff max_udp_size ≠ 0. -/
def qbytes (s : List Nat) (qid rd ty cl udp : Nat) : List Nat :=
  be16 qid ++ [if rd = 0 then 0 else 1, 0] ++ be16 1 ++ be16 0 ++ be16 0 ++ be16 (if udp = 0 then 0 else 1)
    ++ (enc s).1 ++ be16 ty ++ be16 cl ++ (if udp = 0 then [] else [0] ++ be16 41 ++ be16 udp ++ [0, 0, 0, 0, 0, 0])

/-- (return code, *buflenp, *bufp's tag (1 = the buffer, 0 = NULL), the buffer): ARES_EBADNAME (8) when the name does not
  encode or the buffer is longer than 255 + 12 + 4 (+ 11 with max_udp_size ≠ 0). -/
def query (s : List Nat) (qid rd ty cl udp : Nat) : Int × Nat × Nat × List Nat :=
  if (enc s).2 = true ∧ (qbytes s qid rd ty cl udp).length ≤ 255 + 12 + 4 + (if udp = 0 then 0 else 11)
  then (0, (qbytes s qid rd ty cl udp).length, 1, qbytes s qid rd ty cl udp)
  else (8, 0, 0, [])

'''


def lean_file(picks):
    out = [LEAN_HEAD]
    for k, (s, udp, rd, r) in enumerate(picks):
        rc, bl, nn, buf = r
        out.append('-- case %d: name bytes %s, max_udp_size %d, rd %d\n' % (k, s, udp, rd))
        if len(s) > 63:   # bf-696: `lab`'s unfolding over a 64-byte label passes the default maxRecDepth (ADDENDUM 1); the tree's value
            out.append('set_option maxRecDepth 200000 in\n')
        out.append('example : query %s %d %d %d %d %d = (%d, %d, %d, %s) := by\n  simp [query, qbytes, be16, enc, encW, lab]\n\n'
                   % (s, QID, rd, TYPE, CLASS, udp, rc, bl, nn, buf))
    out.append('end Brownfield.CWS\n')
    return ''.join(out)


def main(argv):
    out = argv[1]
    cwi = load('cares_whole_interp', 'cares_whole_interp.py')
    cn = load('cares_native', 'cares_native.py')
    pop = cn.names() + bound_names()   # the acceptance's population, then the six boundary names
    os.makedirs(out)   # refuses an existing OUTDIR
    nat = cwi.native(out, pop)   # builds the verbatim C in OUTDIR and runs every case
    cs = list(cases(pop))
    if len(nat) != len(cs):
        print('REFUSED: %d native rows for %d cases' % (len(nat), len(cs)))
        return 5
    mine = [query(s, QID, rd, TYPE, CLASS, udp) for s, udp, rd in cs]
    bad = [(cs[i], as_native(mine[i]), nat[i]) for i in range(len(cs)) if as_native(mine[i]) != nat[i]]
    print('SPEC vs the native C: cases=%d disagreements=%d' % (len(cs), len(bad)))
    for x in bad[:3]:
        print('   ', x)
    # the shape each mutant needs, counted from the population BEFORE its run
    shape = {'M1': sum(1 for (s, udp, rd), r in zip(cs, mine) if rd and r[0] == 0),
             'M2': sum(1 for (s, udp, rd), r in zip(cs, mine) if udp and r[0] == 0),
             'M3': sum(1 for (s, udp, rd), r in zip(cs, mine)
                       if r[0] == 0 and r[1] == MAXCDNAME + HFIXEDSZ + QFIXEDSZ + (EDNSFIXEDSZ if udp else 0))}
    mut_ok = {}
    for m in ('M1', 'M2', 'M3'):
        d = sum(1 for i, (s, udp, rd) in enumerate(cs) if as_native(query(s, QID, rd, TYPE, CLASS, udp, m)) != nat[i])
        mut_ok[m] = d > 0 if shape[m] else None
        print('mutant %s: cases exercising its shape %d; disagreements %d -> %s' % (
            m, shape[m], d, 'BLIND (no case exercises it)' if not shape[m] else ('RED' if d else 'NOT RED')))
    ok = not bad and all(v is not False for v in mut_ok.values()) and any(mut_ok.values())
    print('VERDICT: names=%d; the spec agrees with the C on every case: %s; every mutant with a case reds: %s -> %s' % (
        len(pop), not bad, all(v is not False for v in mut_ok.values()), 'HOLDS' if ok else 'FAILS'))
    if '--lean' in argv and ok:
        dest = argv[argv.index('--lean') + 1]
        want = [[97], [46], [97, 46, 98], [92, 46], [97, 46], [46, 46], [97] * 64]
        picks = []
        for w in want:
            for i, (s, udp, rd) in enumerate(cs):
                if s == w and (udp, rd) in ((0, 0), (1280, 1)):
                    rc, bl, nn, hx = nat[i]   # the NATIVE row itself is the right side
                    picks.append((s, udp, rd, (int(rc), int(bl), int(nn), list(bytes.fromhex(hx)))))
        missing = [w for w in want if not any(p[0] == w for p in picks)]
        print('LEAN: %d examples from %d names (each a population case, its right side the native output)%s' % (
            len(picks), len(want) - len(missing), ('; NOT IN THE POPULATION: %s' % missing) if missing else ''))
        with open(dest, 'x', encoding='utf-8') as f:
            f.write(lean_file(picks))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
