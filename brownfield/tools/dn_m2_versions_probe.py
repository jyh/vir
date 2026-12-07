"""Row 865 step 4 probe (scratch, no Lean): mirror the planned `back1` (check W's domain with the CLAMPED room) and test the
planned theorem `spec1 = some r -> back1 -> specM2 = some r` on the census + EXTRA and musl_fix_candidates' random 200,000,
at two fuels; then print every closed fact the pin will state. Usage: python3 -I tools/dn_m2_versions_probe.py (from brownfield/; reads tools/ and object-MUSL/ beside it)"""
import importlib.util
import os
import sys

BF = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load(path, name, argv=None):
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


ds = load(os.path.join(BF, 'tools', 'dn_spec.py'), 'dn_spec', ['dn_spec.py'])
mfc = load(os.path.join(BF, 'tools', 'musl_fix_candidates.py'), 'mfc', ['musl_fix_candidates.py'])
dnc = load(os.path.join(BF, 'object-MUSL', 'dn_census.py'), 'dn_census', ['dn_census.py', '/nonexistent'])
CL = ds.CLAMP1
print('CLAMP1 =', CL)


def getd(msg, q):
    return ds._getd(msg, q)


def back1(msg, end, src, space, fuel, room_is_space=False):
    """The planned DNS.dnBack1. room_is_space=True is the REJECTED reading (copies against dest's own cells)."""
    cap = CL if space > CL else space
    room = space if room_is_space else cap
    if src == end or getd(msg, src) == 0:
        return True
    p, nout = src, 0
    for _ in range(fuel):
        b = getd(msg, p)
        if b & 0xC0:
            if p + 1 == end:
                return True
            j = ((b & 0x3F) << 8) | getd(msg, p + 1)
            if j >= end:
                return True
            if not j < p:
                return False
            p = j
        elif b:
            if b + 1 >= end - p or b + 1 > cap:
                return True
            if nout + b + 1 > room:
                return False
            nout += b + 1
            p += b + 1
        else:
            return True
    return True


def fitsS1(msg, end, src, space, fuel):
    """One.dnFitsS1: v1.1.1's own COPY clause against dest's cells (room = space), no pointer clause."""
    cap = CL if space > CL else space
    if src == end or getd(msg, src) == 0:
        return True
    p, nout = src, 0
    for _ in range(fuel):
        b = getd(msg, p)
        if b & 0xC0:
            if p + 1 == end:
                return True
            j = ((b & 0x3F) << 8) | getd(msg, p + 1)
            if j >= end:
                return True
            p = j
        elif b:
            if b + 1 >= end - p or b + 1 > cap:
                return True
            if nout + b + 1 > space:
                return False
            nout += b + 1
            p += b + 1
        else:
            return True
    return True


def check(label, cs, room_is_space):
    n_in = n_ex = n_ret = 0
    first = None
    for name, msg, src, space in cs:
        end = len(msg)
        for fuel in (ds.bound(end), ds.boundM2(src, space)):
            a = ds.spec1(msg, end, src, space, fuel)
            if a is None:
                continue
            n_ret += 1
            if not back1(msg, end, src, space, fuel, room_is_space):
                continue
            n_in += 1
            m = ds.specM2(msg, end, src, space, fuel)
            if m is None or (m[0], m[1]) != (a[0], a[1]):
                n_ex += 1
                if first is None:
                    first = (name, src, space, fuel)
    print('W-THEOREM %s room=%s: (case, fuel) pairs where spec1 returns %d; inside the domain %d; exceptions %d; first %s'
          % (label, 'space' if room_is_space else 'cap', n_ret, n_in, n_ex, first))


census = list(dnc.TARGETED) + dnc.population() + mfc.EXTRA
print('census+EXTRA cases:', len(census))
rnd = mfc.random_pop(200000, 861)
check('census+EXTRA', census, False)
check('random-200000', rnd, False)
# the clamp case, by construction: four 63-byte labels and one 8-byte label, space 300
msgC = sum([[63] + [97] * 63 for _ in range(4)], []) + [8] + [97] * 8 + [0]
check('clamp-case', [('C', msgC, 0, 300)], False)
check('clamp-case', [('C', msgC, 0, 300)], True)

print('--- closed facts (fuel named per fact)')
D = {
    'D1': ([3, 97, 98, 99, 3, 100, 101, 102, 0], 0, 4),
    'D2': ([1, 97, 0], 0, 10),
    'D3': ([192, 0], 0, 10),
    'D4': ([3, 192, 5, 1, 1, 128, 0, 5, 192, 5, 5], 4, 2),
    'X4': ([0xC0, 0x02, 1, 0x61, 0], 0, 10),
    'C': (msgC, 0, 300),
}
for k, (msg, src, space) in D.items():
    end = len(msg)
    for fname, fuel in (('dnBound', ds.bound(end)), ('dnBoundM2', ds.boundM2(src, space))):
        a = ds.spec1(msg, end, src, space, fuel)
        m = ds.specM2(msg, end, src, space, fuel)
        print('%s end %d src %d space %d %s=%d: spec1 %s; specM2 %s; back1 %s; back1(room=space) %s; fitsS1 %s; max byte %d'
              % (k, end, src, space, fname, fuel,
                 None if a is None else (a[0], len(a[1])), None if m is None else (m[0], len(m[1])),
                 back1(msg, end, src, space, fuel), back1(msg, end, src, space, fuel, True),
                 fitsS1(msg, end, src, space, fuel), max(msg)))
