#!/usr/bin/env python3
"""dn_item5_nec.py — STATUS-vir row 860 P5e (PREDICTIONS-MUSL-ITEM5-P5E): the facts P5e's Lean decides at its four class
witnesses, READ FROM THE MIRRORS, so no predicted value is typed.

The witnesses are object-MUSL/dn_census.py's TARGETED cases, selected by tag (refused unless exactly one row matches):
  D1 = T1 (OVERFLOW) · D5 = T4 (CLAMP) · D6 = T11 (BOUND) · D3 = T2 (HANG)
(D1, D3: tools/mk_dn_wit.py's default and --h modes; D5, D6: its --p5e mode.) For each it prints, from tools/dn_spec.py's
v1.1.1 mirror (P5a's, checked against native v1) and S1a's v1.1.2 mirror:
  bound   = dnBound end, (end + 1) / 2
  ends    = DNS.dnEnds1      (v1.1.1's walk ends within the bound)
  fits    = DNS.dnFits1      (every copied label fits min(space, 254) within the bound)
  fitsS1  = One.dnFitsS1 at fuel bound (room = space: P5c's COPY hypothesis; the mirror's fits1 with its 254 clamp lifted)
  v1@bound, v1@end = DNS.dnSpec1 at fuel bound and at fuel end: the return value, or None (no end within that fuel)
  v2      = DNS.dnSpec's return value
and the native class from object-MUSL/dn-census.out (run 3). Each class has a PATTERN, the part of the domain it breaks:
  OVERFLOW  ends, not fits, not fitsS1             (a copy past space itself)
  CLAMP     ends, not fits, fitsS1, v1@bound some  (a copy past 254 within space: in the domain were its room space)
  BOUND     not ends, fits, v1@end some            (v1.1.1 ends, but after the bound)
  HANG      not ends, fits, v1@end None            (no end; DivergeDnExpand proves it never ends)
rc 0 iff every witness reads its census class and its class's pattern.
usage: python3 -I tools/dn_item5_nec.py [--mutant swap]   (swap: D5 and D6 exchange their expected classes; must read rc 1)"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WIT = [('D1', 'T1', 'OVERFLOW'), ('D5', 'T4', 'CLAMP'), ('D6', 'T11', 'BOUND'), ('D3', 'T2', 'HANG')]
PATTERN = {
    'OVERFLOW': lambda f: f['ends'] and not f['fits'] and not f['fitsS1'],
    'CLAMP': lambda f: f['ends'] and not f['fits'] and f['fitsS1'] and f['v1@bound'] is not None,
    'BOUND': lambda f: not f['ends'] and f['fits'] and f['v1@end'] is not None,
    'HANG': lambda f: not f['ends'] and f['fits'] and f['v1@end'] is None,
}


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


def fits_space(SPEC, msg, end, src, space, fuel):
    """One.dnFitsS1: the mirror's fits1 with room = space (its 254 clamp lifted for this call only)."""
    saved = SPEC.CLAMP
    SPEC.CLAMP = 1 << 62
    try:
        return SPEC.fits1(msg, end, src, space, fuel)
    finally:
        SPEC.CLAMP = saved


def main(argv):
    mutant = None
    if argv[1:] == ['--mutant', 'swap']:
        mutant = 'swap'
    elif argv[1:]:
        sys.exit('usage: dn_item5_nec.py [--mutant swap]')
    DOM = load('dn_item5_domain', os.path.join(HERE, 'dn_item5_domain.py'), ['dn_item5_domain.py'])
    CEN, SPEC = DOM.CEN, DOM.SPEC
    rows, _ = DOM.census_lines()
    expect = {d: c for d, _, c in WIT}
    if mutant == 'swap':
        expect['D5'], expect['D6'] = expect['D6'], expect['D5']
    bad = []
    for d, tag, _ in WIT:
        hit = [c for c in CEN.TARGETED if c[0].split(' ')[0] == tag]
        if len(hit) != 1:
            sys.exit('REFUSED: census case %s found %d times' % (tag, len(hit)))
        cname, msg, src, space = hit[0]
        end = len(msg)
        native = [v for k, v in rows.items() if k.split(' ')[0] == tag]
        if len(native) != 1:
            sys.exit('REFUSED: dn-census.out has %d rows for %s' % (len(native), tag))
        ncls = native[0][1]
        b = SPEC.bound(end)
        vb = SPEC.spec1(msg, end, src, space, b)
        ve = SPEC.spec1(msg, end, src, space, end)
        f = {'ends': vb is not None,
             'fits': SPEC.fits1(msg, end, src, space, b),
             'fitsS1': fits_space(SPEC, msg, end, src, space, b),
             'fitsS1@end': fits_space(SPEC, msg, end, src, space, end),
             'v1@bound': None if vb is None else vb[0],
             'v1@end': None if ve is None else ve[0]}
        v2 = SPEC.spec(msg, end, src, space)[0]
        cls = expect[d]
        ok_n, ok_p = ncls == cls, PATTERN[cls](f)
        print('%s (%s) |msg| %d end %d src %d space %d bound %d: ends %s fits %s fitsS1@bound %s fitsS1@end %s '
              'v1@bound %s v1@end %s v2 %s; native %s; expected %s: %s'
              % (d, tag, len(msg), end, src, space, b, f['ends'], f['fits'], f['fitsS1'], f['fitsS1@end'],
                 f['v1@bound'], f['v1@end'], v2, ncls, cls, 'OK' if ok_n and ok_p else 'FAIL'))
        if not ok_n:
            bad.append('%s: native class %s, expected %s' % (d, ncls, cls))
        if not ok_p:
            bad.append('%s: the facts do not meet %s\'s pattern' % (d, cls))
    print('dn_item5_nec%s: %d witnesses; %d failures' % (' --mutant ' + mutant if mutant else '', len(WIT), len(bad)))
    for x in bad:
        print('  FAIL ' + x)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
