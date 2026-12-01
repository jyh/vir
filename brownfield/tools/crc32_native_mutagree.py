"""crc32_native_mutagree.py — STATUS-vir row 560, after the run: which non-empty cases the poly ^ 1 spec mutant AGREES on beyond the
80 zero-register ones. Native = spec on all 1,025 (logs/crc32-native.out), so agreement with native is agreement with the spec.
usage: python3 tools/crc32_native_mutagree.py tools/crc32_native.py      (the polynomial is read from CrcSpec.lean by the tool)
"""
import importlib.util
import sys

spec = importlib.util.spec_from_file_location('cn', sys.argv[1])
cn = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cn)
poly = cn.read_poly()
for pn, crc, d in cn.cases():
    if not d:
        continue
    c0 = (cn.M64 ^ (crc % (1 << 64))) & cn.M32
    if pn == 'zeros' and c0 == 0:
        continue
    a, b = cn.crc32Val(crc, d, poly), cn.crc32Val(crc, d, poly ^ 1)
    if a == b:
        print('agree: %s crc=%#x len=%d c0=%#x value=%#x' % (pn, crc, len(d), c0, a))
