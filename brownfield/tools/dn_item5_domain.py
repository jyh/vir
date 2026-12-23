#!/usr/bin/env python3
"""dn_item5_domain.py — STATUS-vir row 859, second half (PRICE-MUSL-ITEM5): the DOMAIN of musl's packet part 5, read from the
code and CHECKED against the native census (object-MUSL/dn-census.out, run 3, T11 included). No native run and no Lean.

v1.1.1 read as a function (`walk1`): no iteration counter; a label of length b is refused when b + 1 >= end - p or
b + 1 > min(space, 256) (its room test is against the clamped space, which never shrinks as dest advances).

THE DOMAIN: v1.1.1's walk ENDS (a zero byte or a refusal) within (end + 1) // 2 iterations (v1.1.2's counter: i = 0, 2, …
while i < end - base), and every label it copies keeps |out| + b + 1 <= min(space, 254). Off the domain the first violated
clause names the class: a copy past space (OVERFLOW), a copy past 254 within space (CLAMP), an end after (end + 1) // 2
iterations (BOUND), no end at all (HANG).

Three checks, over every census case (11 targeted + 600 drawn):
  C1  the predicted class (AGREE in the domain, else the clause's class) equals the census's class (a printed line, or AGREE
      for a population case the census did not print), and the two count lines match;
  C2  on every printed line where native v1 returned, walk1's return value and dest cells hash to the census's `RET r #h`;
  C3  in the domain, walk1 equals v1.1.2's mirror (tools/dn_spec.py `spec`) on (return value, cells written); off it, where
      v1 returns, they differ.

usage: python3 -I tools/dn_item5_domain.py [--mutant nobound|clamp256|v1room]       rc 0 iff C1-C3 hold on every case
  Each mutant is a CONTROL and must give rc 1: nobound drops the BOUND clause (T11 must leave AGREE); clamp256 puts 256 for
  254 in the copy clause (T4's 255 cells must leave CLAMP); v1room gives v1.1.1 v1.1.2's shrinking room test (T1's overflow
  must vanish).
"""
import hashlib
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
MUT = sys.argv[2] if len(sys.argv) > 2 and sys.argv[1] == '--mutant' else None
if len(sys.argv) > 1 and MUT not in ('nobound', 'clamp256', 'v1room'):
    sys.exit('usage: dn_item5_domain.py [--mutant nobound|clamp256|v1room]')


def load(name, path, argv):
    saved = sys.argv
    sys.argv = argv
    try:
        sp = importlib.util.spec_from_file_location(name, path)
        m = importlib.util.module_from_spec(sp)
        sp.loader.exec_module(m)
    finally:
        sys.argv = saved
    return m


CEN = load('dn_census', os.path.join(ROOT, 'object-MUSL', 'dn_census.py'), ['dn_census.py', '-'])
SPEC = load('dn_spec', os.path.join(HERE, 'dn_spec.py'), ['dn_spec.py'])
OUT = os.path.join(ROOT, 'object-MUSL', 'dn-census.out')


def walk1(msg, end, src, space):
    """v1.1.1 as a function, with the domain's clauses observed on the way. Returns (ret, out, cls) where cls is None in the
    domain, else the first violated clause; ret is None when v1 has no return value (OVERFLOW, HANG)."""
    cap1 = min(space, 256)
    room = min(space, 256 if MUT == 'clamp256' else 254)
    bound = (end + 1) // 2
    out, cls = [], None
    if src == end or msg[src] == 0:
        return -1, out, None
    p, ln = src, -1
    limit = (end + 2) * (space + 2) + 8      # past this many iterations with no end, the walk is in a cycle
    for it in range(limit):
        late = it >= bound and MUT != 'nobound'
        b = msg[p]
        if b & 0xC0:
            if p + 1 == end:
                return -1, out, cls or ('BOUND' if late else None)
            j = ((b & 0x3F) << 8) | msg[p + 1]
            if ln < 0:
                ln = p + 2 - src
            if j >= end:
                return -1, out, cls or ('BOUND' if late else None)
            p = j
        elif b:
            j = b + 1
            if j >= end - p or j > (cap1 - len(out) if MUT == 'v1room' else cap1):
                return -1, out, cls or ('BOUND' if late else None)
            if len(out) + j > space:
                return None, out, 'OVERFLOW'
            if len(out) + j > room and cls is None:
                cls = 'CLAMP'
            out += msg[p + 1:p + 1 + b]
            p += j
            out.append(46 if msg[p] else 0)
        else:
            if ln < 0:
                ln = p + 1 - src
            return ln, out, cls or ('BOUND' if late else None)
    return None, out, 'HANG'


def native_show(r, out, space):
    cells = ','.join('%02x' % c for c in out + [0xAA] * (max(space, 0) - len(out)))
    return 'RET %d #%s' % (r, hashlib.sha256(cells.encode()).hexdigest()[:8])


def census_lines():
    rows, counts = {}, {}
    pat = re.compile(r'^  (.{46}) src=(\d+)\s+space=(\d+)\s+v1: (.*?)\s+v2: (.*?)\s+(AGREE|OVERFLOW|HANG|CLAMP|BOUND|UNEXPLAINED)$')
    for line in open(OUT, encoding='utf-8'):
        line = line.rstrip('\n')
        m = pat.match(line)
        if m:
            rows[m.group(1).rstrip()] = (m.group(4), m.group(6))
            continue
        m = re.match(r'^(TARGETED|POPULATION): (\d+) cases; (.*)$', line)
        if m:
            counts[m.group(1)] = (int(m.group(2)), dict((k, int(v)) for k, v in
                                                       (kv.rsplit(' ', 1) for kv in m.group(3).split(' · '))))
    return rows, counts


def main():
    rows, counts = census_lines()
    bad, n_c2, n_in, n_off_ret = [], 0, 0, 0
    for part, cases in (('TARGETED', CEN.TARGETED), ('POPULATION', CEN.population())):
        pred_counts = {}
        for name, msg, src, space in cases:
            end = len(msg)
            r, out, cls = walk1(msg, end, src, space)
            pred = cls or 'AGREE'
            pred_counts[pred] = pred_counts.get(pred, 0) + 1
            key = name[:46].rstrip()
            v1_shown, got = rows.get(key, (None, 'AGREE' if part == 'POPULATION' else None))
            if got is None:
                bad.append((name, 'C1: no census line for a targeted case'))
                continue
            if pred != got:
                bad.append((name, 'C1: predicted %s, census %s' % (pred, got)))
            if v1_shown is not None and v1_shown.startswith('RET '):
                n_c2 += 1
                if r is None or native_show(r, out, space) != v1_shown:
                    bad.append((name, 'C2: walk1 %s, native v1 %s' % ('none' if r is None else native_show(r, out, space),
                                                                       v1_shown)))
            r2, w2 = SPEC.spec(msg, end, src, space)
            if cls is None:
                n_in += 1
                if (r, out) != (r2, w2):
                    bad.append((name, 'C3: in the domain, walk1 (%d, %d cells) != spec (%d, %d cells)'
                                % (r, len(out), r2, len(w2))))
            elif r is not None:
                n_off_ret += 1
                if (r, out) == (r2, w2):
                    bad.append((name, 'C3: off the domain (%s), walk1 = spec' % cls))
        want = counts.get(part)
        if want is None or want[0] != len(cases) or want[1] != pred_counts:
            bad.append((part, 'C1: census counts %s, predicted %d cases %s' % (want, len(cases), pred_counts)))
        print('%s: %d cases; predicted %s' % (part, len(cases), ' · '.join('%s %d' % kv for kv in sorted(pred_counts.items()))))
    print('dn_item5_domain%s: C1 over %d census cases; C2 over %d printed v1 returns; C3 over %d in the domain and %d off it '
          'with a v1 return; %d failures'
          % (' --mutant ' + MUT if MUT else '', len(CEN.TARGETED) + 600, n_c2, n_in, n_off_ret, len(bad)))
    for name, why in bad:
        print('  FAIL %s: %s' % (name[:46], why))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
