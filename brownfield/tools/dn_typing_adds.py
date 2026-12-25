#!/usr/bin/env python3
"""dn_typing_adds.py — STATUS-vir row 843 S1b (PREDICTIONS-DN-S1B): what each of T's four musl rules (rows 836-837: B1
`--one-region base:end,src`, B2 `--ptr-eq`, B3 `--int-phi`, B4 `--live-load`) adds to the S2-B TYPING of musl v1.1.2's
hardened term (cut_planner.EXTRA `dn_v2_j`), measured against the two hardened terms whose typed lift is already proved
(`cares_whole_j`, row 801 S12; `unesc_w_fixed_j`, row 825 S12). No Lean.

THE MEASURE. Each term's state components are typed from T's layout (a slot's class and its initial value: param/slot bits w,
off/poff/tag int, cap cap, phi and nul by their initial constant). Every node of the dispatcher is typed by a small inference
over T's AST (a letOp's result by its op, a letE's by the atom its code returns, a projection by its slot), and keyed as a FORM:
(node, op with its widths, the operand types). A form of dn_v2_j that occurs in neither proved term is NEW to the typing.
Per rule, the SITES are read by signature:
  B1  the layout's `poff` slots (end, src: Int offsets into base's region) and the statements that read them;
  B2  `prim eq` of two Int operands, neither a constant (an offset equality; the dispatch's tag tests and movechk's zero
      tests compare with a constant);
  B3  the layout's `phi` slots whose initial value is not a Bool (an integer phi);
  B4  T's info['liveload'] rows (a slot re-read from the state where an SSA value was live across blocks).
For each rule: the state components it adds (with types), its sites, the forms at those sites, and which of them are NEW.
The same signatures are counted in the two proved terms (a rule's form can predate the rule).

usage (from brownfield/): python3 -I tools/dn_typing_adds.py            the measurement (rc 0; rc 1 if a form is NEW)
                          python3 -I tools/dn_typing_adds.py --selftest  plants and a control (rc 0 iff every arm holds)
                          python3 -I tools/dn_typing_adds.py --selftest --mutant untyped   (operand types dropped from the
                          form key: arm S2 must go red)
LIMITS (printed with every verdict): a form is T's Python AST, not Lean's typed term; an equal form is an equal SHAPE of
typing obligation, not a proof that the derivation ports; the B1 sites are the reads of its two slots, while every later use of
the offsets is an ordinary `off` slot (strlcpy's form) and is not attributed to B1."""
import collections
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SUBJECT = 'dn_v2_j'
# Every hardened cut_planner.EXTRA term whose S2B typed lift is proved: its TL file is imported by the Typed module named, or by
# the probe or Green module that Typed module imports (read 2026-12-06 from the import lines). Left out: `cares_whole` (the
# unhardened twin of cares_whole_j), dn_v1_j and the subject.
PROVED_BY = {'adler_cvj': 'TypedAvj', 'crc32_cvj': 'TypedCvj', 'strlcpy_mcvj': 'TypedSvj', 'sum_copy_fcvj': 'TypedSfj',
             'unesc_m2_mcvj': 'TypedMj', 'unesc_packed_fixed_mcvj': 'TypedUj', 'unesc_packed_mcvj': 'TypedUpj',
             'unesc_packed_b1_mcvj': 'TypedBj', 'cares_count_mcvj': 'TypedKj', 'cares_count_a1_mcvj': 'TypedKA1j',
             'cares_encode_mcvj': 'TypedEj', 'cares_encode_fixed_mcvj': 'TypedFj', 'cares_size_fixed_mcvj': 'TypedZj',
             'cares_whole_j': 'TypedWj', 'unesc_w_fixed_j': 'TypedUw'}
PROVED = tuple(PROVED_BY)
LIMITS = ('LIMITS: forms are T\'s Python AST, not Lean\'s typed term; an equal form is an equal shape of obligation, not a '
          'ported derivation; B1\'s sites are the reads of its two slots only.')
MUTANT = None


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def die(msg):
    sys.exit('REFUSED: ' + msg)


def slot_types(info, comps):
    """One type per state component after the tag, from the layout class and T's initial value."""
    out = []
    for (cls, s), c in zip(info['layout'], comps[1:]):
        if c[0] == 'bits':
            t = 'bits%d' % c[1]
        elif c[0] == 'int':
            t = 'int'
        elif c[0] == 'bool':
            t = 'bool'
        elif c[0] == 'var':
            t = {'param': None, 'cap': 'cap', 'poff': 'int'}.get(cls)
            if cls == 'param':
                t = 'bits%d' % WIDTHS[c[1]]
            if t is None:
                die('slot (%s, %s): a variable initial value %r of unknown type' % (cls, s, c))
        else:
            die('slot (%s, %s): initial value %r' % (cls, s, c))
        out.append(((cls, s), t))
    return out


WIDTHS = {}


class Typer:
    def __init__(self, stypes):
        self.stypes = stypes                       # index k (1-based component) -> type
        self.forms = collections.Counter()
        self.where = collections.defaultdict(set)   # form -> blocks
        self.sites = collections.defaultdict(list)  # rule -> [(block, form)]
        self.block = None

    def proj(self, o):
        if isinstance(o, tuple) and o and o[0] == 'fst':
            k, e = 0, o[1]
            while isinstance(e, tuple) and e[0] == 'snd':
                k, e = k + 1, e[1]
            if e == ('var', 'x'):
                return k
        return None

    def key(self, node, op, tys):
        return (node, op) if MUTANT == 'untyped' else (node, op, tuple(tys))

    def atom(self, a, env):
        k = self.proj(a)
        if k is not None:
            if k == 0:
                return 'int'
            cls, t = self.stypes[k - 1]
            if cls[0] == 'poff':
                self.sites['B1'].append((self.block, ('read', cls[1], t)))
            return t
        h = a[0]
        if h == 'int':
            return 'int'
        if h == 'bits':
            return 'bits%d' % a[1]
        if h == 'bool':
            return 'bool'
        if h == 'var':
            if a[1] not in env:
                die('unbound variable %r in block %s' % (a[1], self.block))
            return env[a[1]]
        if h == 'pair':
            return 'prod(%s,%s)' % (self.atom(a[1], env), self.atom(a[2], env))
        if h in ('fst', 'snd'):
            return 'proj'
        if h == 'prim':
            tys = [self.atom(x, env) for x in a[2]]
            f = self.key('prim', a[1], tys)
            self.forms[f] += 1
            if a[1] == 'eq' and tys == ['int', 'int'] and not any(x[0] == 'int' for x in a[2]):
                self.sites['B2'].append((self.block, f))
            return 'int' if a[1] in ('add', 'sub', 'mul') else 'bool'
        if h == 'code':
            return 'code'
        die('an atom of unknown form %r' % (a[:1],))

    def opres(self, op, tys):
        if op in ('load',):
            return 'int'
        if op in ('store', 'free'):
            return 'unit'
        if op == 'alloc':
            return 'cap'
        if isinstance(op, tuple) and op[0] == 'm':
            o = op[1]
            if o[0] == 'ofInt':
                return 'bits%d' % o[1]
            if o[0] in ('sext', 'zext', 'trunc'):
                return 'bits%d' % o[2]
            if o[0] in ('toIntS', 'toIntU'):
                return 'int'
            if o[0] == 'cmp':
                return 'bool'
            if o[0] in ('chk', 'bin'):
                return 'bits%d' % o[-1]
        die('an op of unknown result type %r' % (op,))

    def code(self, c, env):
        """The type a code returns (the atom of its `ret`s), recording every form on the way."""
        h = c[0]
        if h == 'letOp':
            tys = [self.atom(x, env) for x in c[2]]
            opk = c[1] if not (isinstance(c[1], tuple) and c[1][0] == 'm') else ('m',) + tuple(c[1][1])
            self.forms[self.key('letOp', opk, tys)] += 1
            env = dict(env)
            env[c[3]] = self.opres(c[1], tys)
            return self.code(c[4], env)
        if h == 'letE':
            t = self.code(c[1], env)
            env = dict(env)
            env[c[2]] = t
            return self.code(c[3], env)
        if h == 'ite':
            tc = self.atom(c[1], env)
            self.forms[self.key('ite', 'test', [tc])] += 1
            t1, t2 = self.code(c[2], env), self.code(c[3], env)
            return t1 if t1 == t2 or t2 == 'jump' else (t2 if t1 == 'jump' else '%s|%s' % (t1, t2))
        if h == 'ret':
            t = self.atom(c[1], env)
            self.forms[self.key('ret', '-', [t])] += 1
            return t
        if h == 'app':
            if c[1] == ('var', 'self'):
                # a jump's tuple: component i that is the projection of slot i is an unchanged copy, not a read
                i, p = 0, c[2]
                while isinstance(p, tuple) and p and p[0] == 'pair':
                    if not (i > 0 and self.proj(p[1]) == i):
                        self.atom(p[1], env)
                    i, p = i + 1, p[2]
                self.atom(p, env)
                self.forms[self.key('jump', '-', [])] += 1
                return 'jump'
            die('an app that is not a jump in block %s' % self.block)
        die('a code of unknown form %r in block %s' % (h, self.block))


def measure(key, CP, CS1, plant=None):
    name, ll, flags, tl = [p for p in CP.EXTRA if p[0] == key][0]
    prog, info, same, nbytes, sha, lname = CP.build(name, ll, flags, tl)
    if not same:
        die('T does not regenerate %s' % tl)
    widths, comps = CS1.initial_tuple(prog)
    WIDTHS.clear()
    WIDTHS.update(widths)
    st = slot_types(info, comps)
    ty = Typer(st)
    blocks = CP.blocks_of(prog, info, nodefault=True)
    if plant is not None:
        blocks = list(blocks) + [(len(blocks), 'PLANT', plant)]
    for k, lab, b in blocks:
        ty.block = '%d:%s' % (k, lab)
        before = collections.Counter(ty.forms)
        ty.code(b, {})
        for f in ty.forms:
            if ty.forms[f] > before[f]:
                ty.where[f].add(k)
    for cls_s, t in st:
        if cls_s[0] == 'phi' and t != 'bool':
            ty.sites['B3'].append(('layout', (cls_s, t)))
    for row in info.get('liveload', []):
        ty.sites['B4'].append(('liveload', tuple(row)))
    return info, st, ty


def fmt(f):
    return ' '.join(str(x) for x in f)


def main(argv):
    global MUTANT
    if '--mutant' in argv:
        MUTANT = argv[argv.index('--mutant') + 1]
        if MUTANT != 'untyped':
            die('unknown mutant %s' % MUTANT)
    os.chdir(ROOT)
    CP = load('cut_planner')
    CS1 = load('mk_cares_whole_s1')
    if '--selftest' in argv:
        return selftest(CP, CS1)
    info, st, ty = measure(SUBJECT, CP, CS1)
    proved = collections.Counter()
    psites = {}
    for p in PROVED:
        _, pst, pty = measure(p, CP, CS1)
        proved.update(pty.forms)
        psites[p] = ({r: len(v) for r, v in pty.sites.items()}, collections.Counter(t for _, t in pst))
    new = sorted((f for f in ty.forms if f not in proved), key=repr)
    print('subject %s: %d state components after the tag; types %s' % (
        SUBJECT, len(st), dict(collections.Counter(t for _, t in st))))
    print('forms: %d distinct in %s, %d distinct in the proved terms (%s); NEW: %d' % (
        len(ty.forms), SUBJECT, len(proved), ', '.join(PROVED), len(new)))
    bsites = set()
    for r, s in ty.sites.items():
        bsites.update(int(b.split(':')[0]) for b, _ in s if b[0].isdigit())
    for f in new:
        print('  NEW %s  x%d in blocks %s; at a B-rule site\'s block: %s' % (
            fmt(f), ty.forms[f], sorted(ty.where[f]), sorted(ty.where[f] & bsites)))
    adds = {'B1': [x for x in st if x[0][0] == 'poff'], 'B3': [x for x in st if x[0][0] == 'phi' and x[1] != 'bool']}
    for r in ('B1', 'B2', 'B3', 'B4'):
        s = ty.sites.get(r, [])
        fs = sorted(set(f for _, f in s if isinstance(f, tuple) and f and f[0] in ('prim', 'letOp')), key=repr)
        print('%s: state components added %s; sites %d %s; forms at its sites %s, NEW among them %d' % (
            r, ['%s %s : %s' % (c, n, t) for (c, n), t in adds.get(r, [])], len(s),
            sorted(set(b for b, _ in s)), [fmt(f) for f in fs], sum(1 for f in fs if f in new)))
    for p in PROVED:
        print('  in %s: the same signatures read %s; component types %s' % (p, psites[p][0], dict(psites[p][1])))
    print(LIMITS)
    print('VERDICT: %d NEW forms' % len(new))
    return 1 if new else 0


def selftest(CP, CS1):
    ok = True
    proved = collections.Counter()
    for p in PROVED:
        proved.update(measure(p, CP, CS1)[2].forms)
    # S1: a plant with an op at a width no term uses (cmp at width 7) reads NEW
    p1 = ('letOp', ('m', ('cmp', 'ult', 7)), [('bits', 7, 1), ('bits', 7, 2)], 'pl', ('ret', ('var', 'pl')))
    _, _, t1 = measure(SUBJECT, CP, CS1, plant=p1)
    n1 = [f for f in t1.forms if f not in proved]
    r1 = any(f[0] == 'letOp' and f[1] == ('m', 'cmp', 'ult', 7) for f in n1)
    # S2: a known op (prim add) at operand types no term uses (two bits32) reads NEW: only the operand typing sees it
    p2 = ('ret', ('prim', 'add', [('bits', 32, 1), ('bits', 32, 2)]))
    _, _, t2 = measure(SUBJECT, CP, CS1, plant=p2)
    n2 = [f for f in t2.forms if f not in proved]
    r2 = any(f[0] == 'prim' and f[1] == 'add' for f in n2)
    # S3: B2's signature counts eq(int slot, int slot) and not eq(int slot, constant)
    sl = ('fst', ('snd', ('snd', ('snd', ('snd', ('snd', ('snd', ('snd', ('snd', ('snd', ('var', 'x')))))))))))
    p3 = ('ite', ('prim', 'eq', [sl, sl]), ('ret', ('int', 0)), ('ite', ('prim', 'eq', [sl, ('int', 0)]),
                                                                    ('ret', ('int', 1)), ('ret', ('int', 2))))
    _, _, t0 = measure(SUBJECT, CP, CS1)
    _, _, t3 = measure(SUBJECT, CP, CS1, plant=p3)
    r3 = len(t3.sites['B2']) == len(t0.sites['B2']) + 1
    # S4 (control): each proved term against the proved union reads 0 NEW
    r4 = all(not [f for f in measure(p, CP, CS1)[2].forms if f not in proved] for p in PROVED)
    for nm, r, what in (('S1', r1, 'plant cmp@7 reads NEW'), ('S2', r2, 'plant add(bits32,bits32) reads NEW'),
                        ('S3', r3, 'B2 counts eq(slot,slot) once, eq(slot,0) never'), ('S4', r4, 'control: proved 0 NEW')):
        print('%s %s: %s' % (nm, 'PASS' if r else 'FAIL', what))
        ok = ok and r
    print('selftest %s%s' % ('PASS' if ok else 'FAIL', ' (mutant %s)' % MUTANT if MUTANT else ''))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
