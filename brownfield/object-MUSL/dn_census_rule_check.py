"""row 840 (PRICE-MUSL-DN-0B FINDING 2): the arm for dn_census.py's HANG rule. RED on the old rule, GREEN on the new.

usage (from brownfield/): python3 -I object-MUSL/dn_census_rule_check.py BUILD_DIR [--census FILE]
  --census FILE  a census module in object-MUSL/ other than dn_census.py (a mutant's copy, beside it so its paths resolve)
The census module is IMPORTED and its native binary built in BUILD_DIR (outside the tree). A shim replaces the module's
`subprocess.run` so that the FIRST call of each case runs with a 1 ms limit (the load-average-43 slowness, made certain); every
later call of the case passes through unchanged. Arms:
  H1  v1 T1 (an ASan WRITE on DEST at +4) reads ASAN at DEST+4, not HANG   (the old rule reads HANG: the red)
  H2  v2 T1 reads RET -1                                                    (a slow first run of a returning case)
  H3  v1 T2 (a pointer to itself) still reads HANG                          (the rule must not lose the true hang)
  H4  a case whose every run times out while ASan is writing its report reads OTHER, never HANG: a PLANT (every call raises
      TimeoutExpired carrying a partial `ERROR: AddressSanitizer` report as bytes, as POSIX subprocess.run attaches it)
rc 0 when every arm passes."""
import importlib.util
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def load(build, census):
    spec = importlib.util.spec_from_file_location('dn_census', os.path.join(HERE, census))
    m = importlib.util.module_from_spec(spec)
    old = sys.argv
    sys.argv = ['dn_census.py', build]
    try:
        spec.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


class Shim:
    """The module's subprocess, with `run` wrapped: the first `first` calls get a 1 ms limit."""
    def __init__(self, first, plant=False):
        self.first, self.n, self.plant = first, 0, plant
        self.TimeoutExpired = subprocess.TimeoutExpired

    def run(self, *a, **kw):
        self.n += 1
        if self.plant:
            raise subprocess.TimeoutExpired(a[0], kw.get('timeout'), output=b'',
                                            stderr=b'==1==ERROR: AddressSanitizer: heap-buffer-overflow on address 0x')
        if self.n <= self.first:
            kw['timeout'] = 0.001
        return subprocess.run(*a, **kw)

    def __getattr__(self, name):
        return getattr(subprocess, name)


def main():
    census = sys.argv[sys.argv.index('--census') + 1] if '--census' in sys.argv else 'dn_census.py'
    dnc = load(sys.argv[1], census)
    print('dn_census_rule_check: the rule of %s' % census)
    dnc.build()
    case = {c[0].split(' ')[0]: c for c in dnc.TARGETED}
    fails = []

    def one(rel, tag, first, plant=False):
        dnc.subprocess = Shim(first, plant)
        _, msg, src, space = case[tag]
        try:
            return dnc.run(rel, msg, src, space)
        finally:
            dnc.subprocess = subprocess

    def arm(name, got, ok):
        print('%s %s: %s' % ('PASS' if ok else 'FAIL', name, dnc.show(got)))
        if not ok:
            fails.append(name)

    o = one('v1', 'T1', 1)
    arm('H1 v1 T1, first run 1 ms', o, o[0] == 'ASAN' and o[2:] == ('WRITE', 'DEST', 4))
    o = one('v2', 'T1', 1)
    arm('H2 v2 T1, first run 1 ms', o, o[:2] == ('RET', -1))
    o = one('v1', 'T2', 1)
    arm('H3 v1 T2, first run 1 ms', o, o == ('HANG',))
    o = one('v1', 'T1', 0, plant=True)
    arm('H4 v1 T1, every run times out mid-report (plant)', o, o[0] == 'OTHER')
    print('dn_census_rule_check: %d arm(s) failed%s' % (len(fails), ''.join('\n  ' + f for f in fails)))
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
