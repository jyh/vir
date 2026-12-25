"""STATUS-vir row 890: the population for musl inet_pton's differential, shared by the model, the native runner and the T
comparator (each loads this file by path). A case is (af, s): s a C string (no NUL), copied into a heap block of exactly
len(s) + 1 bytes; a0 is a heap block of exactly a0len(af) bytes, every byte FILL (0xAA) before the call.

The strings are GRAMMAR-BUILT, not exhaustive: the bug needs seven groups, "::" and one more group (16 bytes), out of reach
of enumeration. Candidates, deduplicated in this order:
  V4   af=2:  '.'.join of 1..4 groups from G4, plus 5 groups from ('1', '')                       (IPv4's whole parser)
  V6S  af=30: an optional ':' + ':'.join of 1..10 groups from ('', '1')                          (the structure: '::' anywhere)
  V6C  af=30: an optional ':' + ':'.join of 1..4 groups from G6                                 (each group's content)
  V6B  af=30: an optional ':' + ':'.join of 8..10 groups, all '1' but one '' at each position, the LAST group each of G6
                                                                                                (the bug's neighbourhood)
  AFX  af=0 and af=10 (Linux's AF_INET6, not this box's): G6 each, so a non-INET af returns -1 untouched
The candidates that reach S6's DROPPED path (need_v4, decided by model_890.outcome) are EXCLUDED: S6 returns there without
v1.1.7's recursive IPv4 parse, so it is not v1.1.7 there. The RESULTS names that limit beside its verdict.
"""
import importlib.util
import itertools
import os

G4 = ('', '0', '1', '00', '01', '255', '256', '1000', 'a')
G6 = ('', '1', 'ffff', 'FfF0', '12345', 'g', '1.2')
HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location('model_890', os.path.join(HERE, 'model_890.py'))
M = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(M)


def a0len(af):
    return 4 if af == M.AF_INET else 16


def _candidates():
    seen = set()

    def emit(af, s):
        key = (af, s)
        if key not in seen:
            seen.add(key)
            return [key]
        return []

    out = []
    for k in range(1, 5):
        for g in itertools.product(G4, repeat=k):
            out += emit(M.AF_INET, '.'.join(g).encode())
    for g in itertools.product(('1', ''), repeat=5):
        out += emit(M.AF_INET, '.'.join(g).encode())
    for pre in ('', ':'):
        for k in range(1, 11):
            for g in itertools.product(('', '1'), repeat=k):
                out += emit(M.AF_INET6, (pre + ':'.join(g)).encode())
        for k in range(1, 5):
            for g in itertools.product(G6, repeat=k):
                out += emit(M.AF_INET6, (pre + ':'.join(g)).encode())
        for k in range(8, 11):
            for hole in range(k):
                for last in G6:
                    g = ['1'] * k
                    g[hole] = ''
                    g[-1] = last if hole != k - 1 else ''
                    out += emit(M.AF_INET6, (pre + ':'.join(g)).encode())
    for af in (0, 10):
        for g in G6:
            out += emit(af, g.encode())
    return out


_ALL = _candidates()
_KEPT = [(af, s) for af, s in _ALL if not M.outcome(af, s, a0len(af))[3]]


def cases():
    return iter(_KEPT)


def size():
    return len(_KEPT)


def candidates():
    return len(_ALL)


def excluded():
    return len(_ALL) - len(_KEPT)


def hexof(s):
    return s.hex() if s else '-'


def unhex(h):
    return b'' if h == '-' else bytes.fromhex(h)
