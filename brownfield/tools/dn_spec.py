#!/usr/bin/env python3
"""dn_spec.py — the SPEC of musl v1.1.2's __dn_expand (row 843, S1a): a Python mirror, its check against the NATIVE binary on
every census case, and the generator of Brownfield/DnSpec.lean.

usage: python3 -I tools/dn_spec.py --native BUILD_DIR [--mutant clamp256]   (BUILD_DIR outside the tree: the census builds there)
       python3 -I tools/dn_spec.py --lean BUILD_DIR OUT.lean                 (the Lean spec, one example per census case)

The spec is v1.1.2's own algorithm, read as a function of the message: `base` is offset 0 of `msg`, `end` and `src` are offsets
into it (B1's ASSUMED contract: 0 ≤ src ≤ end = len(msg)), and the result is (the return value, the cells written to dest in
order). The iteration bound (`i < end - base`, step 2) and the clamp (254) are the spec's, so BOUND and CLAMP are what it says,
not departures from it. A label copy writes the label's bytes and then '.' (46) or 0 by the byte after it.

--native runs object-MUSL/dn_census.py's build and its 611 cases (TARGETED + POPULATION) for v2 only, and compares the native
`RET r DEST cells` with the mirror's (r, written ++ the untouched 0xAA cells). rc 1 on any disagreement.
--mutant clamp256 checks the CONTROL: the mirror with the clamp at 256 must DISAGREE with the native binary (rc 1), on exactly
the census's CLAMP cases (T3, T4).
--lean writes the Lean spec; each example's right side is the NATIVE output of that case, never the mirror's.
LIMITS: the census population (seed 834: lengths 1..12 over a 10-byte palette) and the targeted cases; space ≥ 0 only (the native
driver's); src ≤ end only (B1). The mirror is checked against native; the Lean text is checked against native by its examples.

THE v1.1.1 MODE (row 860, PRICE-MUSL-ITEM5 (a) P5a): v1.1.1's spec `walk1` at FUEL (it has no counter) and the DOMAIN of packet
part 5 (v1.1.1 ends within v1.1.2's bound (end + 1) // 2, and every label it copies fits min(space, 254)).
       python3 -I tools/dn_spec.py --native1 BUILD_DIR [--mutant v1room]       (the v1.1.1 mirror against native, C1-C3)
       python3 -I tools/dn_spec.py --lean1 BUILD_DIR OUT.lean [--mutant v1room] (Brownfield/DnSpec1.lean)
Both run BOTH native versions on every census case and classify each pair by dn_census.py's own `classify`; the class counts
must equal object-MUSL/dn-census.out's (run 3), else REFUSE. C1: the domain holds exactly where the native class is AGREE.
C2: where native v1 returns, v1.1.1 at fuel `end` gives that return and dest's cells. C3: in the domain, v1.1.1 at the bound
equals v1.1.2's spec; off it, where v1 returns, it does not. --lean1 writes one example per check per case, each right side
NATIVE (C1's class, C2's outcome) or the other Lean spec (C3). --mutant v1room is the CONTROL: walk1 and fits1 given v1.1.2's
shrinking room test (cap - |out|); it must red C1 exactly where the census reads OVERFLOW and v1room's copy is refused.

THE M2 MODE (row 864, DESIGN-MUSL-AGENT-FIX's choice; the object is row 863's object-MUSL/dn_expand_m2.c): M2's spec `walkM2`
(walk1 with the room LEFT, cap - |out|, and the pointer bound p) at the fuel `boundM2` = src + 2 * max(cap, 0) + 1.
       python3 -I tools/dn_spec.py --nativeM2 BUILD_DIR [--mutant noself]   (CM1: the mirror at boundM2 against native)
       python3 -I tools/dn_spec.py --leanM2 BUILD_DIR OUT.lean              (Brownfield/DnSpecM2.lean)
The population is musl_fix_candidates.py's (dn_census's 611 + its EXTRA 5), run natively on the OBJECT's bytes. --nativeM2 also
prints the bound's slack: the cases where boundM2 - 1 ends nothing. --mutant noself (the CONTROL) puts back v1.1.1's pointer
bound `j >= end`: CM1 must red on exactly the cases where musl_fix_candidates' K-room model at that fuel differs from M2's.
"""
import importlib.util, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CLAMP = 254


def spec(msg, end, src, space, clamp=None):
    """(ret, written): v1.1.2 read as a function. Every read is in range under its own checks (asserted)."""
    clamp = CLAMP if clamp is None else clamp
    cap = clamp if space > clamp else space

    def rd(p):
        assert 0 <= p < len(msg), ('read out of range', p)
        return msg[p]
    out = []
    if src == end or rd(src) == 0:
        return -1, out
    p, ln = src, -1
    for _ in range((end + 1) // 2):            # i = 0, 2, 4, … while i < end - base
        b = rd(p)
        if b & 0xC0:
            if p + 1 == end:
                return -1, out
            j = ((b & 0x3F) << 8) | rd(p + 1)
            if ln < 0:
                ln = p + 2 - src
            if j >= end:
                return -1, out
            p = j
        elif b:
            j = b + 1
            if j >= end - p or j > cap - len(out):
                return -1, out
            out += [rd(p + 1 + k) for k in range(b)]
            p += b + 1
            out.append(46 if rd(p) else 0)
        else:
            if ln < 0:
                ln = p + 1 - src
            return ln, out
    return -1, out


def census(build_dir):
    sys.argv = ['dn_census.py', build_dir]
    spec_ = importlib.util.spec_from_file_location('dn_census', os.path.join(ROOT, 'object-MUSL', 'dn_census.py'))
    m = importlib.util.module_from_spec(spec_)
    spec_.loader.exec_module(m)
    m.build()
    return m, m.TARGETED + m.population()


def native_rows(build_dir):
    m, cases = census(build_dir)
    rows = []
    for name, msg, src, space in cases:
        o = m.run('v2', msg, src, space)
        rows.append((name, msg, src, space, o))
    return rows


def as_native(r, written, space):
    cap = max(space, 0)
    cells = written + [0xAA] * (cap - len(written))
    return ('RET', r, ','.join('%02x' % c for c in cells))


def main_native(build_dir, clamp):
    rows = native_rows(build_dir)
    bad = []
    for name, msg, src, space, o in rows:
        r, w = spec(msg, len(msg), src, space, clamp)
        if len(w) > max(space, 0):
            bad.append((name, 'the mirror wrote %d cells into %d' % (len(w), space)))
        elif as_native(r, w, space) != o:
            bad.append((name, 'native %s, mirror RET %d wrote %d' % (o[:2], r, len(w))))
    print('dn_spec --native%s: %d cases, %d disagree' % (' (clamp %d)' % clamp if clamp != CLAMP else '', len(rows), len(bad)))
    for name, why in bad:
        print('  DISAGREE %s: %s' % (name[:50], why))
    print('LIMITS: the census population (seed 834) and its targeted cases; space >= 0; src <= end (B1).')
    return 1 if bad else 0


LEAN_HEAD = '''/-
  GENERATED by tools/dn_spec.py --lean (STATUS-vir row 843, S1a). Do not edit; regenerate.
  The SPEC of musl v1.1.2's __dn_expand: `dnSpec msg en src space` = (the return value, the cells written to dest, in order).
  `base` is offset 0 of `msg`; `en` (end) and `src` are offsets into it. ASSUMED (B1): 0 ≤ src ≤ en = msg.length. The
  iteration bound (i < end - base, step 2) and the clamp (254) are v1.1.2's own, so BOUND and CLAMP are the spec's.
  Each example's right side is the NATIVE binary's output on one census case (object-MUSL/dn_census.py, v2, ASan -O0):
  the return value, and dest's `space` cells after the call (170 = 0xAA where nothing was written).
-/
import Brownfield.DnExpandWit
import Brownfield.DnExpandWitH

namespace Brownfield.DNS

/-- One walk of v1.1.2's loop: `n` iterations left, `p` the read offset, `out` the cells written so far, `ln` the compressed
  length (-1 while unset). A pointer byte (`*p & 0xc0`) jumps; a nonzero length byte copies its label and then '.' or 0;
  a zero byte ends the name. -/
def walk (msg : List Int) (en src cap : Int) : Nat → Int → List Int → Int → Int × List Int
  | 0, _, out, _ => (-1, out)
  | n + 1, p, out, ln =>
    let b := (msg.getD p.toNat 0).toNat
    if b &&& 0xC0 ≠ 0 then
      if p + 1 = en then (-1, out)
      else
        let j : Int := (((b &&& 0x3F) <<< 8) ||| (msg.getD (p + 1).toNat 0).toNat : Nat)
        let ln' := if ln < 0 then p + 2 - src else ln
        if j ≥ en then (-1, out) else walk msg en src cap n j out ln'
    else if b ≠ 0 then
      if (b : Int) + 1 ≥ en - p ∨ (b : Int) + 1 > cap - out.length then (-1, out)
      else
        let q := p + b + 1
        walk msg en src cap n q
          (out ++ (List.range b).map (fun k => msg.getD (p.toNat + 1 + k) 0)
               ++ [if msg.getD q.toNat 0 ≠ 0 then 46 else 0]) ln
    else (if ln < 0 then p + 1 - src else ln, out)

/-- v1.1.2: -1 at once when src is end or points at a zero byte; else the walk, with (end + 1) / 2 iterations (i = 0, 2, …
  while i < end - base) and dest's room clamped to 254. -/
def dnSpec (msg : List Int) (en src space : Int) : Int × List Int :=
  if src = en ∨ msg.getD src.toNat 0 = 0 then (-1, [])
  else walk msg en src (if space > 254 then 254 else space) ((en + 1) / 2).toNat src [] (-1)

/-- dest's `space` cells after the call, from 0xAA: the written cells, then the untouched ones. -/
def dnDest (space : Int) (w : List Int) : List Int := w ++ List.replicate (space.toNat - w.length) 170

/-- The whole observable outcome: (the return value, dest's cells). -/
def dnOut (msg : List Int) (en src space : Int) : Int × List Int :=
  ((dnSpec msg en src space).1, dnDest space (dnSpec msg en src space).2)

open Brownfield.DNW in
/-- D1 (census T1, the overflow v1.1.1 faults on): v1.1.2 returns -1, having written the first label and its dot. -/
example : dnOut msgD1 endD1 srcD1 spaceD1 = (-1, [97, 98, 99, 46]) := by decide +kernel

open Brownfield.DNW in
/-- D2 (census T6, the plain name "a"): 3, and "a" NUL-ended. -/
example : dnOut msgD2 endD2 srcD2 spaceD2 = (3, [97, 0, 170, 170, 170, 170, 170, 170, 170, 170]) := by decide +kernel

open Brownfield.DNW in
/-- D3 (census T2, the pointer to itself): -1 at the iteration bound, nothing written. -/
example : dnOut msgD3 endD3 srcD3 spaceD3 = (-1, [170, 170, 170, 170, 170, 170, 170, 170, 170, 170]) := by decide +kernel
'''


def lean_lit(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def main_lean(build_dir, out_path):
    rows = native_rows(build_dir)
    by = {name: o for name, msg, src, space, o in rows}
    # the three D examples are written in LEAN_HEAD; their right sides must be the native outputs of T1, T6, T2
    for nm, want in [('T1 ', (-1, [97, 98, 99, 46])), ('T6 ', (3, [97, 0] + [170] * 8)), ('T2 ', (-1, [170] * 10))]:
        hits = [o for n, o in by.items() if n.startswith(nm)]
        cells = [int(h, 16) for h in hits[0][2].split(',') if h] if hits and hits[0][0] == 'RET' else None
        if len(hits) != 1 or hits[0][0] != 'RET' or (hits[0][1], cells) != want:
            raise SystemExit('REFUSE: the head example for %s is not the native output (%r)' % (nm, hits[:1]))
    # the D stores must be the census cases they cite
    lines = [LEAN_HEAD]
    for k, (name, msg, src, space, o) in enumerate(rows):
        if o[0] != 'RET':
            raise SystemExit('REFUSE: case %s is not a RET natively (%r): v1.1.2 returns on every census case' % (name, o))
        cells = [int(h, 16) for h in o[2].split(',') if h]
        big = len(msg) > 64 or len(cells) > 64
        lines.append('-- case %d: %s' % (k, name))
        if big:
            lines.append('set_option maxRecDepth 200000 in')
        lines.append('example : dnOut %s %d %d %d = (%d, %s) := by decide +kernel\n' % (
            lean_lit(msg), len(msg), src, space, o[1], lean_lit(cells)))
    lines.append('end Brownfield.DNS\n')
    with open(out_path, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    print('dn_spec --lean: wrote %s: 3 D examples + %d census examples' % (out_path, len(rows)))
    return 0


# ---- THE v1.1.1 MODE (row 860, P5a) -------------------------------------------------------------------------------------
CLAMP1 = 256           # v1.1.1: `if (space > 256) space = 256;`, and its room test `j > space` never shrinks


def _getd(msg, q):
    """Lean's `msg.getD q.toNat 0`."""
    q = max(q, 0)
    return msg[q] if q < len(msg) else 0


def spec1(msg, end, src, space, fuel, v1room=False):
    """v1.1.1 read as a function at FUEL (the Lean `dnSpec1`): None = no end within `fuel` iterations, else (ret, written).
    v1room (the CONTROL) gives it v1.1.2's shrinking room test, cap - |out|."""
    cap = CLAMP1 if space > CLAMP1 else space
    if src == end or _getd(msg, src) == 0:
        return -1, []
    p, out, ln = src, [], -1
    for _ in range(fuel):
        b = _getd(msg, p)
        if b & 0xC0:
            if p + 1 == end:
                return -1, out
            j = ((b & 0x3F) << 8) | _getd(msg, p + 1)
            if ln < 0:
                ln = p + 2 - src
            if j >= end:
                return -1, out
            p = j
        elif b:
            if b + 1 >= end - p or b + 1 > (cap - len(out) if v1room else cap):
                return -1, out
            q = p + b + 1
            out = out + [_getd(msg, p + 1 + k) for k in range(b)] + [46 if _getd(msg, q) else 0]
            p = q
        else:
            return (p + 1 - src if ln < 0 else ln), out
    return None


def fits1(msg, end, src, space, fuel, v1room=False):
    """The domain's COPY clause (the Lean `dnFits1`): along v1.1.1's own branches for `fuel` iterations, every label it
    copies keeps |out| + b + 1 <= min(space, 254)."""
    cap = CLAMP1 if space > CLAMP1 else space
    room = CLAMP if space > CLAMP else space
    if src == end or _getd(msg, src) == 0:
        return True
    p, n_out = src, 0
    for _ in range(fuel):
        b = _getd(msg, p)
        if b & 0xC0:
            if p + 1 == end:
                return True
            j = ((b & 0x3F) << 8) | _getd(msg, p + 1)
            if j >= end:
                return True
            p = j
        elif b:
            if b + 1 >= end - p or b + 1 > (cap - n_out if v1room else cap):
                return True
            if n_out + b + 1 > room:
                return False
            n_out += b + 1
            p += b + 1
        else:
            return True
    return True


def bound(end):
    """v1.1.2's iteration bound: i = 0, 2, 4, … while i < end - base (the Lean `dnBound`)."""
    return (end + 1) // 2


def dom1(msg, end, src, space, v1room=False):
    """THE DOMAIN (the Lean `dnDom1`): v1.1.1 ends within the bound, and every label it copies there fits."""
    return spec1(msg, end, src, space, bound(end), v1room) is not None and fits1(msg, end, src, space, bound(end), v1room)


def census_counts():
    """The class counts dn-census.out (run 3) records, per part."""
    counts = {}
    for line in open(os.path.join(ROOT, 'object-MUSL', 'dn-census.out'), encoding='utf-8'):
        if line.startswith(('TARGETED: ', 'POPULATION: ')):
            part, rest = line.rstrip('\n').split(': ', 1)
            n, cl = rest.split(' cases; ')
            counts[part] = (int(n), dict((k, int(v)) for k, v in (kv.rsplit(' ', 1) for kv in cl.split(' · '))))
    return counts


def rows1(build_dir):
    """Every census case run NATIVELY for both versions, classified by dn_census.py's own `classify`. REFUSES on an OTHER or
    UNEXPLAINED pair, or when the class counts differ from dn-census.out's."""
    m, _ = census(build_dir)
    rows, got = [], {}
    for part, cases in (('TARGETED', m.TARGETED), ('POPULATION', m.population())):
        cnt = {}
        for name, msg, src, space in cases:
            a, b = m.run('v1', msg, src, space), m.run('v2', msg, src, space)
            cls = m.classify(a, b, space)
            if cls == 'UNEXPLAINED' or 'OTHER' in (a[0], b[0]):
                raise SystemExit('REFUSE: case %s reads %s (v1 %r, v2 %r)' % (name, cls, a[:2], b[:2]))
            cnt[cls] = cnt.get(cls, 0) + 1
            rows.append((name, msg, src, space, a, b, cls))
        got[part] = (len(cases), cnt)
    want = census_counts()
    if got != want:
        raise SystemExit('REFUSE: the native classes %r differ from dn-census.out (run 3) %r' % (got, want))
    return rows, got


def checks1(rows, v1room):
    """C1-C3 of the v1.1.1 mirror against the native rows: (failures, counts)."""
    bad, n = [], {'C1': 0, 'C2': 0, 'C3in': 0, 'C3off': 0, 'hang_none_at_end': 0, 'hang': 0}
    for name, msg, src, space, a, b, cls in rows:
        end = len(msg)
        n['C1'] += 1
        if dom1(msg, end, src, space, v1room) != (cls == 'AGREE'):
            bad.append((name, 'C1: domain %s, native class %s' % (dom1(msg, end, src, space, v1room), cls)))
        if a[0] == 'RET':
            n['C2'] += 1
            r = spec1(msg, end, src, space, end, v1room)
            if r is None or as_native(r[0], r[1], space) != a:
                bad.append((name, 'C2: v1.1.1 at fuel end %s, native v1 %r' % ('none' if r is None else r[0], a[:2])))
        s2 = spec(msg, end, src, space)
        if cls == 'AGREE':
            n['C3in'] += 1
            if spec1(msg, end, src, space, bound(end), v1room) != s2:
                bad.append((name, 'C3: in the domain, v1.1.1 at the bound != v1.1.2'))
        elif a[0] == 'RET':
            n['C3off'] += 1
            if spec1(msg, end, src, space, end, v1room) == s2:
                bad.append((name, 'C3: off the domain (%s), v1.1.1 = v1.1.2' % cls))
        if a[0] == 'HANG':
            n['hang'] += 1
            n['hang_none_at_end'] += spec1(msg, end, src, space, end, v1room) is None
    return bad, n


def main_native1(build_dir, v1room):
    rows, got = rows1(build_dir)
    bad, n = checks1(rows, v1room)
    for part in ('TARGETED', 'POPULATION'):
        print('%s: %d cases; native %s (= dn-census.out run 3)'
              % (part, got[part][0], ' · '.join('%s %d' % kv for kv in sorted(got[part][1].items()))))
    print('dn_spec --native1%s: C1 over %d cases; C2 over %d native v1 returns; C3 over %d in the domain and %d off it with a '
          'v1 return; native v1 HANG cases with no end at fuel end: %d of %d; %d failures'
          % (' --mutant v1room' if v1room else '', n['C1'], n['C2'], n['C3in'], n['C3off'], n['hang_none_at_end'], n['hang'],
             len(bad)))
    for name, why in bad:
        print('  FAIL %s: %s' % (name[:50], why))
    return 1 if bad else 0


LEAN1_HEAD = '''/-
  GENERATED by tools/dn_spec.py --lean1 (STATUS-vir row 860, PRICE-MUSL-ITEM5 (a) P5a). Do not edit; regenerate.
  The SPEC of musl v1.1.1's __dn_expand, beside v1.1.2's (Brownfield/DnSpec.lean, the same namespace), and the DOMAIN of
  packet part 5: where the two versions are to return the same thing. ASSUMED (B1): 0 ≤ src ≤ en = msg.length.
  v1.1.1 has no iteration counter (`for (;;)`), so `walk1` takes FUEL: `none` = no end within that many iterations. Its
  room test is against space clamped to 256, which never shrinks as dest advances (v1.1.2's is dend - dest, dend at 254).
  Per census case (object-MUSL/dn_census.py, BOTH versions run natively, ASan -O0, classified by its own `classify`):
    C1  `dnDom1` holds exactly where the native class is AGREE;
    C2  where native v1 returns, `dnOut1` at fuel `en` is that return and dest's `space` cells (170 = 0xAA untouched);
    C3  in the domain, `dnSpec1` at v1.1.2's bound `dnBound en` is `some (dnSpec …)`; off it, where v1 returns, it is not.
  Each right side is NATIVE (C1's class, C2's outcome) or the other Lean spec (C3), never a Python mirror's.
-/
import Brownfield.DnSpec

namespace Brownfield.DNS

/-- One walk of v1.1.1's loop: `n` is FUEL, `p` the read offset, `out` the cells written so far, `ln` the compressed length
  (-1 while unset). The branches are `walk`'s text except the room test, `b + 1 > cap` against the clamped space. -/
def walk1 (msg : List Int) (en src cap : Int) : Nat → Int → List Int → Int → Option (Int × List Int)
  | 0, _, _, _ => none
  | n + 1, p, out, ln =>
    let b := (msg.getD p.toNat 0).toNat
    if b &&& 0xC0 ≠ 0 then
      if p + 1 = en then some (-1, out)
      else
        let j : Int := (((b &&& 0x3F) <<< 8) ||| (msg.getD (p + 1).toNat 0).toNat : Nat)
        let ln' := if ln < 0 then p + 2 - src else ln
        if j ≥ en then some (-1, out) else walk1 msg en src cap n j out ln'
    else if b ≠ 0 then
      if (b : Int) + 1 ≥ en - p ∨ (b : Int) + 1 > cap then some (-1, out)
      else
        let q := p + b + 1
        walk1 msg en src cap n q
          (out ++ (List.range b).map (fun k => msg.getD (p.toNat + 1 + k) 0)
               ++ [if msg.getD q.toNat 0 ≠ 0 then 46 else 0]) ln
    else some (if ln < 0 then p + 1 - src else ln, out)

/-- The domain's COPY clause along walk1's own branches for `n` iterations: every label walk1 copies keeps
  out.length + b + 1 ≤ room. -/
def fits1 (msg : List Int) (en cap room : Int) : Nat → Int → List Int → Bool
  | 0, _, _ => true
  | n + 1, p, out =>
    let b := (msg.getD p.toNat 0).toNat
    if b &&& 0xC0 ≠ 0 then
      if p + 1 = en then true
      else
        let j : Int := (((b &&& 0x3F) <<< 8) ||| (msg.getD (p + 1).toNat 0).toNat : Nat)
        if j ≥ en then true else fits1 msg en cap room n j out
    else if b ≠ 0 then
      if (b : Int) + 1 ≥ en - p ∨ (b : Int) + 1 > cap then true
      else
        let q := p + b + 1
        decide ((out.length : Int) + b + 1 ≤ room) &&
          fits1 msg en cap room n q
            (out ++ (List.range b).map (fun k => msg.getD (p.toNat + 1 + k) 0)
                 ++ [if msg.getD q.toNat 0 ≠ 0 then 46 else 0])
    else true

/-- v1.1.1 at fuel `n`: -1 at once when src is end or points at a zero byte; else walk1, its room test against space
  clamped to 256 (`if (space > 256) space = 256;`). -/
def dnSpec1 (msg : List Int) (en src space : Int) (n : Nat) : Option (Int × List Int) :=
  if src = en ∨ msg.getD src.toNat 0 = 0 then some (-1, [])
  else walk1 msg en src (if space > 256 then 256 else space) n src [] (-1)

/-- v1.1.1's whole observable outcome at fuel `n`: (the return value, dest's `space` cells), as `dnOut`. -/
def dnOut1 (msg : List Int) (en src space : Int) (n : Nat) : Option (Int × List Int) :=
  (dnSpec1 msg en src space n).map fun r => (r.1, dnDest space r.2)

/-- v1.1.2's iteration bound: i = 0, 2, 4, … while i < end - base, so (en + 1) / 2 iterations (`dnSpec`'s fuel). -/
def dnBound (en : Int) : Nat := ((en + 1) / 2).toNat

/-- The domain's END clause: v1.1.1 ends (a zero byte or a refusal) within v1.1.2's bound. -/
def dnEnds1 (msg : List Int) (en src space : Int) : Bool :=
  (dnSpec1 msg en src space (dnBound en)).isSome

/-- The domain's COPY clause: within that bound, every label v1.1.1 copies fits min(space, 254), v1.1.2's clamped room. -/
def dnFits1 (msg : List Int) (en src space : Int) : Bool :=
  if src = en ∨ msg.getD src.toNat 0 = 0 then true
  else fits1 msg en (if space > 256 then 256 else space) (if space > 254 then 254 else space) (dnBound en) src []

/-- THE DOMAIN of packet part 5: both clauses. Off it, the first clause v1.1.1 breaks names the class: a copy past space
  (OVERFLOW), a copy past 254 within space (CLAMP), an end after the bound (BOUND), no end (HANG). -/
abbrev dnDom1 (msg : List Int) (en src space : Int) : Prop :=
  dnEnds1 msg en src space = true ∧ dnFits1 msg en src space = true

open Brownfield.DNW in
/-- D1 (census T1, the overflow v1.1.1 faults on): outside the domain. -/
example : ¬ dnDom1 msgD1 endD1 srcD1 spaceD1 := by decide +kernel

open Brownfield.DNW in
/-- D2 (census T6, the plain name "a"): in the domain; v1.1.1 returns 3, and "a" NUL-ended. -/
example : dnDom1 msgD2 endD2 srcD2 spaceD2 := by decide +kernel

open Brownfield.DNW in
example : dnOut1 msgD2 endD2 srcD2 spaceD2 endD2.toNat = some (3, [97, 0, 170, 170, 170, 170, 170, 170, 170, 170]) := by
  decide +kernel

open Brownfield.DNW in
/-- D3 (census T2, the pointer to itself, where v1.1.1 hangs natively): outside the domain, and no end within `en`
  iterations (the theorem that it never ends is DNH.v1_diverges_D3). -/
example : ¬ dnDom1 msgD3 endD3 srcD3 spaceD3 := by decide +kernel

open Brownfield.DNW in
example : dnSpec1 msgD3 endD3 srcD3 spaceD3 endD3.toNat = none := by decide +kernel
'''

V1ROOM_OLD = '(b : Int) + 1 > cap then'
V1ROOM_NEW = '(b : Int) + 1 > cap - out.length then'
V1ROOM_NOTE = ('  ⛔ MUTANT v1room (a CONTROL, NOT the spec): walk1 and fits1 are given v1.1.2\'s shrinking room test (cap - out.length).\n'
               '  C1 must red exactly where the census reads OVERFLOW and the shrinking test refuses the copy; nothing else.\n')


def lean1_text(rows, v1room):
    head = LEAN1_HEAD
    if v1room:
        assert head.count(V1ROOM_OLD) == 2, head.count(V1ROOM_OLD)
        head = head.replace(V1ROOM_OLD, V1ROOM_NEW)
        head = head.replace('Do not edit; regenerate.\n', 'Do not edit; regenerate.\n' + V1ROOM_NOTE, 1)
    lines = [head]
    for k, (name, msg, src, space, a, b, cls) in enumerate(rows):
        end = len(msg)
        lit = '%s %d %d %d' % (lean_lit(msg), end, src, space)
        rd = 'set_option maxRecDepth 200000 in\n' if end > 64 or max(space, 0) > 64 else ''
        lines.append('-- case %d: %s (native: %s)' % (k, name, cls))
        lines.append('%sexample : %sdnDom1 %s := by decide +kernel' % (rd, '' if cls == 'AGREE' else '¬ ', lit))
        if a[0] == 'RET':
            cells = [int(h, 16) for h in a[2].split(',') if h]
            lines.append('%sexample : dnOut1 %s %d = some (%d, %s) := by decide +kernel' % (rd, lit, end, a[1], lean_lit(cells)))
        if cls == 'AGREE':
            lines.append('%sexample : dnSpec1 %s (dnBound %d) = some (dnSpec %s) := by decide +kernel' % (rd, lit, end, lit))
        elif a[0] == 'RET':
            lines.append('%sexample : dnSpec1 %s %d ≠ some (dnSpec %s) := by decide +kernel' % (rd, lit, end, lit))
        lines.append('')
    lines.append('end Brownfield.DNS\n')
    return '\n'.join(lines)


def main_lean1(build_dir, out_path, v1room):
    rows, _ = rows1(build_dir)
    by = {name.split(' ')[0]: (a, cls) for name, msg, src, space, a, b, cls in rows}
    # the head examples are written in LEAN1_HEAD; they must say what native says of T1, T6 and T2
    if by['T1'][1] != 'OVERFLOW':
        raise SystemExit('REFUSE: the head example for T1 (D1) says OVERFLOW; native reads %s' % by['T1'][1])
    if by['T6'][1] != 'AGREE' or by['T6'][0] != ('RET', 3, ','.join(['61', '00'] + ['aa'] * 8)):
        raise SystemExit('REFUSE: the head examples for T6 (D2) are not native (%r, %s)' % by['T6'])
    if by['T2'][0] != ('HANG',):
        raise SystemExit('REFUSE: the head examples for T2 (D3) say v1 hangs; native reads %r' % (by['T2'][0],))
    text = lean1_text(rows, v1room)
    with open(out_path, 'x', encoding='utf-8') as f:
        f.write(text)
    n_c2 = sum(1 for r in rows if r[4][0] == 'RET')
    n_c3 = sum(1 for r in rows if r[6] == 'AGREE' or r[4][0] == 'RET')
    print('dn_spec --lean1%s: wrote %s: 5 D examples + %d census cases (C1 %d, C2 %d, C3 %d examples)'
          % (' --mutant v1room' if v1room else '', out_path, len(rows), len(rows), n_c2, n_c3))
    return 0


# ---- THE M2 MODE (row 864, DESIGN-MUSL-AGENT-FIX's choice M2; its object is row 863's) ---------------------------------
# M2 is v1.1.1 with two edits: `space -= j;` after the label's room test (so the test reads the room LEFT, cap - |out|, as
# every label writes exactly j = b + 1 cells) and `j >= p-base` for `j >= end-base` (a pointer must point before itself).
M2_C = os.path.join(ROOT, 'object-MUSL', 'dn_expand_m2.c')


def specM2(msg, end, src, space, fuel, noself=False):
    """M2 read as a function at FUEL (the Lean `dnSpecM2`): None = no end within `fuel` iterations, else (ret, written,
    iterations used). noself (the CONTROL) puts back v1.1.1's pointer bound `j >= end` (musl_fix_candidates' K-room)."""
    cap = CLAMP1 if space > CLAMP1 else space
    if src == end or _getd(msg, src) == 0:
        return -1, [], 0
    p, out, ln = src, [], -1
    for it in range(1, fuel + 1):
        b = _getd(msg, p)
        if b & 0xC0:
            if p + 1 == end:
                return -1, out, it
            j = ((b & 0x3F) << 8) | _getd(msg, p + 1)
            if ln < 0:
                ln = p + 2 - src
            if j >= (end if noself else p):
                return -1, out, it
            p = j
        elif b:
            if b + 1 >= end - p or b + 1 > cap - len(out):
                return -1, out, it
            out = out + [_getd(msg, p + 1 + k) for k in range(b)] + [46 if _getd(msg, p + b + 1) else 0]
            p += b + 1
        else:
            return (ln if ln >= 0 else p + 1 - src), out, it
    return None


def boundM2(src, space):
    """The fuel walkM2_ends proves enough (the Lean `dnBoundM2`): src + 2 * max(cap, 0) + 1, cap = space clamped to 256. The
    measure p + 2 * max(cap - |out|, 0) starts there less one and falls by >= 1 on every iteration that does not return."""
    cap = CLAMP1 if space > CLAMP1 else space
    return src + 2 * max(cap, 0) + 1


def _load(name, path, argv=None):
    sp = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(sp)
    old = sys.argv
    if argv is not None:
        sys.argv = argv
    try:
        sp.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


def rowsM2(build_dir):
    """musl_fix_candidates' population (dn_census 611 + its EXTRA 5) run NATIVELY on the OBJECT of record dn_expand_m2.c
    (musl_fix_candidates.build, ASan -O0, as dn_v1), and M2's model at the same case. REFUSES unless the object is the text
    musl_fix_candidates.patched(M2) builds."""
    mfc = _load('musl_fix_candidates', os.path.join(HERE, 'musl_fix_candidates.py'))
    dnc = _load('dn_census', os.path.join(ROOT, 'object-MUSL', 'dn_census.py'), ['dn_census.py', build_dir])
    row = [c for c in mfc.CANDIDATES if c[0] == 'M2']
    text = open(M2_C, encoding='utf-8').read()
    if len(row) != 1 or text != mfc.patched('M2', row[0][2]):
        raise SystemExit('REFUSE: %s is not musl_fix_candidates.patched(M2)' % M2_C)
    d = os.path.join(build_dir, 'M2')
    os.makedirs(d)
    mfc.build(dnc, d, 'M2', text)
    dnc.B = d
    return [(name, msg, src, space, dnc.run('v1', msg, src, space), mfc.model(row[0][1], msg, src, space))
            for name, msg, src, space in mfc.cases(dnc)], mfc


def main_nativeM2(build_dir, noself):
    """CM1: at its bound, specM2 gives native's return and dest cells on every case. Then the bound's SLACK: the cases where
    one iteration less ends nothing (the mutant bound src + 2 * cap's counterexamples). --mutant noself must red CM1 on exactly
    the cases where musl_fix_candidates' model of K-room at the same fuel differs from its model of M2 (`predicted`)."""
    rows, mfc = rowsM2(build_dir)
    kroom = [c for c in mfc.CANDIDATES if c[0] == 'K-room'][0][1]
    keep, bad, tight, pred, used = mfc.HANG_STEPS, [], [], 0, 0
    for name, msg, src, space, o, m in rows:
        end, fuel = len(msg), boundM2(src, space)
        r = specM2(msg, end, src, space, fuel, noself)
        if r is None or as_native(r[0], r[1], space) != o:
            bad.append(name)
        if not noself:
            used = max(used, r[2] if r else 0)
            if specM2(msg, end, src, space, fuel - 1) is None:
                tight.append((name, msg, src, space, fuel))
        mfc.HANG_STEPS = fuel
        pred += mfc.model(kroom, msg, src, space) != m
        mfc.HANG_STEPS = keep
    print('dn_spec --nativeM2%s: object %s; %d cases (dn_census 611 + musl_fix_candidates EXTRA %d)' % (
        ' --mutant noself' if noself else '', os.path.relpath(M2_C, ROOT), len(rows), len(mfc.EXTRA)))
    print('CM1 (specM2 at boundM2 = native return and dest cells): %d of %d differ%s' % (
        len(bad), len(rows), (': ' + ', '.join(n.split(' ')[0] for n in bad[:12])) if bad else ''))
    if noself:
        print('predicted (model K-room at the bound != model M2): %d' % pred)
        return 0 if len(bad) == pred else 1
    print('most iterations any case used: %d; cases where boundM2 - 1 ends nothing: %d%s' % (
        used, len(tight), ''.join('\n  %s src=%d space=%d bound=%d msg=%s' % (n.split(' ')[0], s, sp, f, lean_lit(mm))
                                  for n, mm, s, sp, f in tight[:5])))
    return 1 if bad else 0


LEANM2_HEAD = '''/-
  GENERATED by tools/dn_spec.py --leanM2 (STATUS-vir row 864, DESIGN-MUSL-AGENT-FIX's choice M2). Do not edit; regenerate.
  The SPEC of the AGENT-WRITTEN fix M2 (object-MUSL/dn_expand_m2.c, row 863): v1.1.1 (`walk1`, Brownfield/DnSpec1.lean) with
  `space -= j;` after the label's room test and `j >= p-base` for `j >= end-base`. Every label writes exactly b + 1 cells, so
  the room LEFT is cap - out.length; `walkM2` reads it so and keeps walk1's arguments. ASSUMED (B1): 0 ≤ src ≤ en = msg.length.
  Per case (musl_fix_candidates.py's population: object-MUSL/dn_census.py's 611 + its EXTRA 5), one example: at the fuel
  `dnBoundM2`, `dnOutM2` is what the object returns NATIVELY (ASan -O0) and dest's `space` cells (170 = 0xAA untouched).
  That this fuel is always enough is `walkM2_ends` (Brownfield/DnSpecM2Ends.lean, written by hand).
-/
import Brownfield.DnSpec1

namespace Brownfield.DNS

/-- One walk of M2's loop: `n` is FUEL, `p` the read offset, `out` the cells written so far, `ln` the compressed length
  (-1 while unset). walk1's text but two tests: a pointer must point before itself (`j ≥ p` refuses), and the label's room
  test is against the room left, `cap - out.length`. -/
def walkM2 (msg : List Int) (en src cap : Int) : Nat → Int → List Int → Int → Option (Int × List Int)
  | 0, _, _, _ => none
  | n + 1, p, out, ln =>
    let b := (msg.getD p.toNat 0).toNat
    if b &&& 0xC0 ≠ 0 then
      if p + 1 = en then some (-1, out)
      else
        let j : Int := (((b &&& 0x3F) <<< 8) ||| (msg.getD (p + 1).toNat 0).toNat : Nat)
        let ln' := if ln < 0 then p + 2 - src else ln
        if j ≥ p then some (-1, out) else walkM2 msg en src cap n j out ln'
    else if b ≠ 0 then
      if (b : Int) + 1 ≥ en - p ∨ (b : Int) + 1 > cap - out.length then some (-1, out)
      else
        let q := p + b + 1
        walkM2 msg en src cap n q
          (out ++ (List.range b).map (fun k => msg.getD (p.toNat + 1 + k) 0)
               ++ [if msg.getD q.toNat 0 ≠ 0 then 46 else 0]) ln
    else some (if ln < 0 then p + 1 - src else ln, out)

/-- M2 at fuel `n`: -1 at once when src is end or points at a zero byte; else walkM2, space clamped to 256 as in v1.1.1. -/
def dnSpecM2 (msg : List Int) (en src space : Int) (n : Nat) : Option (Int × List Int) :=
  if src = en ∨ msg.getD src.toNat 0 = 0 then some (-1, [])
  else walkM2 msg en src (if space > 256 then 256 else space) n src [] (-1)

/-- M2's whole observable outcome at fuel `n`: (the return value, dest's `space` cells), as `dnOut1`. -/
def dnOutM2 (msg : List Int) (en src space : Int) (n : Nat) : Option (Int × List Int) :=
  (dnSpecM2 msg en src space n).map fun r => (r.1, dnDest space r.2)

/-- The fuel `walkM2_ends` proves enough: src + 2 · max(cap, 0) + 1, cap = space clamped to 256. -/
def dnBoundM2 (src space : Int) : Nat := (src + 2 * max (if space > 256 then 256 else space) 0 + 1).toNat

'''


def main_leanM2(build_dir, out_path):
    rows, _ = rowsM2(build_dir)
    lines = [LEANM2_HEAD]
    for k, (name, msg, src, space, o, _m) in enumerate(rows):
        if o[0] != 'RET':
            raise SystemExit('REFUSE: case %s is not a RET natively (%r): M2 returns on every case' % (name, o))
        end = len(msg)
        cells = [int(h, 16) for h in o[2].split(',') if h]
        rd = 'set_option maxRecDepth 200000 in\n' if end > 64 or max(space, 0) > 64 else ''
        lines.append('-- case %d: %s' % (k, name))
        lines.append('%sexample : dnOutM2 %s %d %d %d (dnBoundM2 %d %d) = some (%d, %s) := by decide +kernel\n' % (
            rd, lean_lit(msg), end, src, space, src, space, o[1], lean_lit(cells)))
    lines.append('end Brownfield.DNS\n')
    with open(out_path, 'x', encoding='utf-8') as f:
        f.write('\n'.join(lines))
    print('dn_spec --leanM2: wrote %s: %d examples, each right side the object\'s native outcome' % (out_path, len(rows)))
    return 0


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['--nativeM2'] and len(a) in (2, 4):
        if len(a) == 4 and a[2:] != ['--mutant', 'noself']:
            sys.exit(__doc__)
        sys.exit(main_nativeM2(a[1], len(a) == 4))
    if a[:1] == ['--leanM2'] and len(a) == 3:
        sys.exit(main_leanM2(a[1], a[2]))
    if a[:1] == ['--native'] and len(a) in (2, 4):
        clamp = 256 if a[2:] == ['--mutant', 'clamp256'] else CLAMP
        if len(a) == 4 and clamp == CLAMP:
            sys.exit(__doc__)
        sys.exit(main_native(a[1], clamp))
    if a[:1] == ['--lean'] and len(a) == 3:
        sys.exit(main_lean(a[1], a[2]))
    mut = a[-2:] == ['--mutant', 'v1room']
    core = a[:-2] if mut else a
    if core[:1] == ['--native1'] and len(core) == 2:
        sys.exit(main_native1(core[1], mut))
    if core[:1] == ['--lean1'] and len(core) == 3:
        sys.exit(main_lean1(core[1], core[2], mut))
    sys.exit(__doc__)
