#!/usr/bin/env python3
"""olean_twice.py: row 1090: will Lean refuse a file's imports because two of them declare one name?

usage: python3 -I -B tools/olean_twice.py FILE...        (any cwd; writes nothing) FILE: Lean files, new or not      under a second
       python3 -I -B tools/olean_twice.py --selftest     a few seconds

bf-1426 waited for the lock and died in its first line: `import Brownfield.S2B.TotalUv failed, environment already contains 'Brownfield.UV.TVdv.tot' from Brownfield.SudoP2ExactUv`. Each of the two was green, and no file had imported both.
It is prebuild.py's fourth check. For each FILE: the closure of its imports is taken from the .olean files (of FILE itself, and of another FILE that has none yet, from the `import` lines), the names of the constants are read out of them, and a name that two modules declare is judged by Lean's own rule (Lean/Environment.lean, `subsumesInfo`): it passes iff both are theorems with one type, the same level parameters and the same `all`; anything else is REFUSED. Such doubles are common and harmless (`f.eq_1`, made by simp in two files), so they are counted and not printed.
Exit 0 iff nothing is refused, 1 if a name is, or if a module of these projects has no .olean or one that cannot be read, 2 on a usage error. The last line is `olean_twice: N refused over K file(s); ...`.
LIMITS: only the projects that brownfield's manifest has by path, and brownfield itself, are read; mathlib, x86lean and Lean are not, nor is a double between one of them and a file here. Two types are taken for the same when Lean's own 64 bits of data on them agree, 32 of these a hash (row 1096: walked node by node, the types of all 1,333 pairs that were here then say the same as these bits; and of 48 pairs of modules Lean itself refused the 36 that this script refuses, each at the module and the name that it gives first: logs/bf-1463.log). An axiom that is declared twice is refused, where Lean may let it pass. The .olean files are read as they are: a module whose source is younger is counted as `older than its source`, for the build will make it again. The names that a FILE without an .olean declares are not known.
"""
import json
import os
import re
import struct
import sys

BF = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THM = 2
LEAN_SAID = 'Brownfield.S2BS.wjTa'                     # logs/bf-1460.log, the name in Lean's message


class Bad(Exception):
    pass


def roots():
    """[(where the .olean files are, where the sources are)], brownfield first"""
    man = json.load(open(os.path.join(BF, 'lake-manifest.json'), encoding='utf-8'))
    dirs = [BF] + [os.path.normpath(os.path.join(BF, p['dir'])) for p in man['packages'] if p['type'] == 'path']
    return [(os.path.join(d, '.lake', 'build', 'lib', 'lean'), [d] + ([os.path.join(os.path.dirname(BF), 'k7')] if d == BF else [])) for d in dirs]


def foreign():
    """where the .olean files of everything else are"""
    pk = os.path.join(BF, '.lake', 'packages')
    return [os.path.join(pk, d, '.lake', 'build', 'lib', 'lean') for d in sorted(os.listdir(pk))]


class Olean:
    """the imports and the constants of one .olean file, format 2: the base at byte 80, the root's address at byte 88"""

    def __init__(self, path):
        with open(path, 'rb') as f:
            self.b = f.read()
        b = self.b
        if b[:5] != b'olean' or len(b) < 96:
            raise Bad('it is not an .olean file')
        if b[5] != 2:
            raise Bad('it has format %d, and this script reads format 2' % b[5])
        self.base, root = struct.unpack_from('<QQ', b, 80)
        self.memo = {}
        try:
            f, tag = self.fields(root)
            if len(f) != 5 or tag != 0:
                raise Bad('its root has %d fields and not 5' % len(f))
            self.imports = [self.name(self.fields(p)[0][0]) for p in self.array(f[0])]
            names, infos = [self.name(p) for p in self.array(f[1])], self.array(f[2])
            if len(names) != len(infos):
                raise Bad('it has %d names and %d constants' % (len(names), len(infos)))
            self.constants = dict(zip(names, infos))
            for n, p in self.constants.items():          # the two arrays go side by side
                if self.name(self.fields(self.value(p))[0][0]) != n:
                    raise Bad('the constant beside the name %s has another' % n)
        except (struct.error, IndexError, UnicodeDecodeError, RecursionError) as e:
            raise Bad('it cannot be read: %s' % type(e).__name__)

    def head(self, p):
        o = p - self.base
        if p & 1 or not 96 <= o < len(self.b):
            raise Bad('an address in it is outside of it')
        _, _, n, tag = struct.unpack_from('<iHBB', self.b, o)
        return o, n, tag

    def fields(self, p):
        o, n, tag = self.head(p)
        return struct.unpack_from('<%dQ' % n, self.b, o + 8), tag

    def array(self, p):
        o, _, tag = self.head(p)
        if tag != 246:
            raise Bad('an array was expected in it')
        return struct.unpack_from('<%dQ' % struct.unpack_from('<Q', self.b, o + 8)[0], self.b, o + 24)

    def name(self, p):
        if p & 1:
            return ''
        if p not in self.memo:
            (q, s), tag = self.fields(p)
            if tag == 1:
                o, _, t = self.head(s)
                if t != 249:
                    raise Bad('a string was expected in it')
                x = self.b[o + 32:o + 31 + struct.unpack_from('<Q', self.b, o + 8)[0]].decode()
            else:
                x = str(s >> 1)
            self.memo[p] = (self.name(q) + '.' + x).lstrip('.')
        return self.memo[p]

    def names(self, p):
        """a list of names"""
        out = []
        while not p & 1:
            (a, p), _ = self.fields(p)
            out.append(self.name(a))
        return out

    def value(self, info):
        """the ConstantVal under a ConstantInfo: name, level parameters, type"""
        return self.fields(self.fields(info)[0][0])[0][0]

    def judged(self, n):
        """what Lean compares of a constant that is declared twice; its first entry is the kind"""
        f, kind = self.fields(self.constants[n])
        (_, lv, ty), _ = self.fields(self.value(self.constants[n]))
        o, k, _ = self.head(ty)
        data = struct.unpack_from('<Q', self.b, o + 8 + 8 * k)[0]
        return kind, self.names(lv), data, self.names(self.fields(f[0])[0][2]) if kind == THM else None


BLANK = re.compile(r'\s+|--[^\n]*|/-(?![-!])')
IMPORT = re.compile(r'(?:module|prelude)(?!\S)|(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(?!all\s)([^\s/-]\S*)')


def blank(s, i):
    """the first place at or behind i that is neither white space nor in a comment; comments nest"""
    while m := BLANK.match(s, i):
        i = m.end()
        if m.group().startswith('/-'):
            deep = 1
            while deep:
                m = re.compile(r'/-|-/').search(s, i)
                if m is None:
                    raise Bad('a comment in its text has no end')
                deep, i = deep + (1 if m.group() == '/-' else -1), m.end()
    return i


def text_imports(path):
    """the imports in the header of a Lean file, read word by word as Lean does: lines and columns say nothing. An `import` that starts a line behind the header is a refusal, whatever stands right behind the word (row 1097: `import-- c` and `import«A»` are imports to Lean, and were passed over here without a word): this script has not understood the header, or Lean will not."""
    s, out = open(path, encoding='utf-8').read(), []
    i = blank(s, 0)
    while m := IMPORT.match(s, i):
        out += [m.group(1)] if m.group(1) else []
        i = blank(s, m.end())
    if re.search(r'^\s*(?:public\s+)?(?:meta\s+)?import\b', re.sub(r'/-.*?-/', ' ', s[i:], flags=re.S), re.M):
        raise Bad('an import stands behind the header of its text')
    return out


class Tree:
    def __init__(self, files, own=None, other=None):
        self.own, self.other = own or roots(), other or foreign()
        self.read = {}
        self.new = {}                                    # a FILE that is a module of these projects, by its name
        for f in files:
            for _, srcs in self.own:
                for s in srcs:
                    r = os.path.relpath(f, s)
                    if not r.startswith('..'):
                        self.new[r[:-5].replace(os.sep, '.')] = f
        self.old = set()

    def module(self, m):
        """('own', Olean), ('new', its imports) or ('foreign', None)"""
        if m in self.read:
            return self.read[m]
        rel = m.replace('.', os.sep)
        got = None
        for lib, srcs in self.own:
            p = os.path.join(lib, rel + '.olean')
            src = [s for s in (os.path.join(d, rel + '.lean') for d in srcs) if os.path.isfile(s)]
            if os.path.isfile(p):
                try:
                    got = ('own', Olean(p))
                except Bad as e:
                    raise Bad('%s: %s' % (m, e))
                if src and os.path.getmtime(src[0]) > os.path.getmtime(p):
                    self.old.add(m)
            elif src and m in self.new:
                got = ('new', text_imports(src[0]))
            elif src:
                raise Bad('%s has a source and no .olean: build it, or name it as a FILE' % m)
            if got:
                break
        else:
            top = m.split('.')[0]
            if top not in ('Init', 'Lean', 'Std', 'Lake') and not any(os.path.isfile(os.path.join(d, rel + '.olean')) for d in self.other):
                raise Bad('%s is found nowhere' % m)
            got = ('foreign', None)
        self.read[m] = got
        return got

    def judge(self, imports):
        """(modules read, names declared twice that pass, [(name, first module, second module, why)])"""
        order, seen = [], set()
        todo = [(m, False) for m in reversed(imports)]
        while todo:                                      # Lean's order: a module comes behind its imports, so the first name found is the one that Lean gives
            m, behind = todo.pop()
            if behind:
                order.append(m)
                continue
            if m in seen:
                continue
            seen.add(m)
            kind, x = self.module(m)
            if kind != 'foreign':
                todo.append((m, True))
                todo += [(i, False) for i in reversed(x.imports if kind == 'own' else x)]
        where, passed, bad = {}, 0, []
        for m in order:
            kind, x = self.module(m)
            for n in x.constants if kind == 'own' else ():
                if n not in where:
                    where[n] = m
                    continue
                a, b = self.read[where[n]][1].judged(n), x.judged(n)
                if a[0] == b[0] == THM and a == b:
                    passed += 1
                else:
                    bad.append((n, where[n], m, 'not both theorems' if not a[0] == b[0] == THM else 'the types differ' if a[2] != b[2] else 'other level parameters or `all`'))
        return len(order), passed, bad


def main(files, tree=None):
    T = tree or Tree(files)
    refused = modules = passed = 0
    for f in files:
        try:
            k, p, bad = T.judge(text_imports(f))
        except Bad as e:
            print('  UNREAD  %s: %s' % (os.path.basename(f), e))
            refused += 1
            continue
        modules, passed = modules + k, passed + p
        refused += len(bad)
        for n, a, b, why in bad[:12]:
            print('  TWICE  %s: %s stands in %s and in %s (%s)' % (os.path.basename(f), n, a, b, why))
        if len(bad) > 12:
            print('  and %d names more of %s' % (len(bad) - 12, os.path.basename(f)))
    print('olean_twice: %d refused over %d file(s); %d modules read, %d older than their source, %d doubles that Lean lets pass' % (refused, len(files), modules, len(T.old), passed))
    return 1 if refused else 0


def selftest():
    import contextlib
    import io
    import shutil
    import tempfile
    arms = []

    def out(files, tree=None):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = main(files, tree)
        return rc, buf.getvalue()

    # T1: every file here that has an .olean was green, so Lean took its imports: no name may be refused. (An import whose own .olean is gone, as X86WitCr's, is UNREAD.)
    lib = roots()[0][0]
    green = []
    for d, _, fs in os.walk(os.path.join(BF, 'Brownfield')):
        green += [os.path.join(d, f) for f in fs if f.endswith('.lean') and os.path.isfile(os.path.join(lib, os.path.relpath(os.path.join(d, f), BF)[:-5] + '.olean'))]
    rc, o = out(sorted(green))
    m = re.search(r'^olean_twice: (\d+) refused over (\d+) file\(s\); .*, (\d+) doubles', o, re.M)
    lost = re.findall(r'^  UNREAD  .* has a source and no \.olean', o, re.M)
    arms.append(('T1 the imports of %d green files: no name refused, %s doubles that Lean lets pass; %d files not read, an import has no .olean' % (len(green) - len(lost), m.group(3) if m else '?', len(lost)),
                 m is not None and '  TWICE  ' not in o and int(m.group(1)) == len(lost) and rc == (1 if lost else 0) and int(m.group(2)) == len(green) and len(green) - len(lost) > 800 and int(m.group(3)) > 0))
    with tempfile.TemporaryDirectory(prefix='olean_twice_') as d:
        def plant(name, *imports):
            p = os.path.join(d, name)
            with open(p, 'x', encoding='utf-8') as f:
                f.write('/-\nimport Not.This.One\n-/\n' + ''.join('import %s\n' % i for i in imports))
            return p
        # T2 and T3: two pairs of the tree, given to Lean itself (logs/bf-1459.log and bf-1460.log). The pair of bf-1426 is one no more: the second file imports the first
        A, B = 'Brownfield.S2B.TypedEj', 'Brownfield.S2B.TypedWj'
        rc, o = out([plant('Pair.lean', A, B)])
        arms.append(('T2 RED: two files with definitions of one name, and the first is the name that Lean gives', rc == 1 and o.startswith('  TWICE  Pair.lean: %s stands in %s and in %s (not both theorems)' % (LEAN_SAID, A, B))))
        with open(os.path.join(d, 'Behind.lean'), 'x', encoding='utf-8') as f:
            f.write('import %s\n\ndef x := 1\nimport %s\n' % (A, B))
        rc, o = out([os.path.join(d, 'Behind.lean')])
        arms.append(('T10 RED: an import behind the header: a refusal and no pass', rc == 1 and 'UNREAD' in o and 'behind the header' in o))
        for i, (what, text) in enumerate((('a comment', 'import %s\nimport-- c\n%s\n' % (A, B)), ('a name in guillemets', 'import %s\nimport«%s».%s\n' % (A, *B.split('.', 1))))):
            p = os.path.join(d, 'Tight%d.lean' % i)
            with open(p, 'x', encoding='utf-8') as f:
                f.write(text)
            rc, o = out([p])
            arms.append(('T11 RED: an import with %s right behind the word: a refusal and no pass' % what, rc == 1 and 'UNREAD' in o and 'behind the header' in o))
        arms.append(('T3 each of the two alone passes', [out([plant(n, i)])[0] for n, i in (('One.lean', A), ('Two.lean', B))] == [0, 0]))
        rc, o = out([plant('Tot.lean', 'Brownfield.S2B.TotalUp', 'Brownfield.SudoP1ExactUp')])
        arms.append(('T3 two files with the same three theorems `.tot` pass, as with Lean', rc == 0 and ': 0 refused' in o))
        # the same pair as T2, its two imports written as Lean reads them too (attempts/Read1096Spelt.lean asks Lean's own `parseImports`)
        for i, (what, text) in enumerate((('two spaces', 'import %s\nimport  %s\n'), ('one line', 'import %s import %s\n'), ('a space in front', 'import %s\n  import %s\n'),
                                          ('comments between', '-- /- \n/- a /- b -/ -/ import %s -- c\n/- d -/ import\n%s\n'))):
            p = os.path.join(d, 'Spelt%d.lean' % i)
            with open(p, 'x', encoding='utf-8') as f:
                f.write(text % (A, B))
            rc, o = out([p])
            arms.append(('T9 RED: the imports of T2 with %s' % what, rc == 1 and ': %s stands in %s and in %s ' % (LEAN_SAID, A, B) in o))
        # a small tree of its own: copies of one real .olean, with one thing changed in each
        own = [(os.path.join(d, 'lib'), [os.path.join(d, 'src')])]
        os.makedirs(own[0][0])
        os.makedirs(own[0][1][0])
        real = os.path.join(lib, 'Brownfield', 'GreenStrlcpy1.olean')
        X = Olean(real)
        thm = [n for n in X.constants if X.judged(n)[0] == THM]
        other = [n for n in X.constants if X.judged(n)[0] != THM]
        assert thm and other, 'REFUSED: GreenStrlcpy1 is not what the plants are made from'

        def copy(name, change=None):
            p = os.path.join(own[0][0], name + '.olean')
            shutil.copyfile(real, p)
            if change:
                with open(p, 'r+b') as f:
                    f.seek(change[0])
                    f.write(change[1])

        def tree(files=()):
            return Tree(list(files), own, foreign() + [r[0] for r in roots()])
        copy('CopyA')
        copy('CopyB')
        both = plant('Both.lean', 'CopyA', 'CopyB')
        k, p, bad = tree().judge(['CopyA', 'CopyB'])
        arms.append(('T4 RED: one file under two names: its %d theorems pass, its %d other constants do not' % (len(thm), len(other)), (k, p, sorted(x[0] for x in bad)) == (2, len(thm), sorted(other))))
        ty = X.fields(X.value(X.constants[thm[0]]))[0][2]
        at, n, _ = X.head(ty)
        at += 8 + 8 * n
        copy('CopyC', (at, bytes([X.b[at] ^ 1])))
        k, p, bad = tree().judge(['CopyA', 'CopyC'])
        hit = [x[0] for x in bad if x[3] == 'the types differ']
        same = [t for t in thm if X.fields(X.value(X.constants[t]))[0][2] == ty]
        arms.append(('T5 RED: another type under one theorem of the second file: that one is refused too', sorted(hit) == sorted(same) and thm[0] in hit and p == len(thm) - len(same)))
        copy('Form3', (5, b'\x03'))
        with open(os.path.join(own[0][0], 'Short.olean'), 'xb') as f:
            f.write(X.b[:200000])
        with open(os.path.join(own[0][0], 'Empty.olean'), 'xb') as f:
            pass
        with open(os.path.join(own[0][1][0], 'NoOlean.lean'), 'x') as f:
            f.write('import CopyA\n')
        for name, said in (('Form3', 'format 3'), ('Short', 'outside of it'), ('Empty', 'not an .olean'), ('NoOlean', 'no .olean'), ('Nowhere', 'found nowhere')):
            rc, o = out([plant(name + 'Use.lean', name)], tree())
            arms.append(('T6 RED: %s: a refusal and no pass' % name, rc == 1 and 'UNREAD' in o and said in o))
        src = os.path.join(own[0][1][0], 'NoOlean.lean')
        rc, o = out([plant('New.lean', 'NoOlean', 'CopyB'), src], tree([src]))
        arms.append(('T7 RED: a new file among the FILEs is followed by its text: the double behind it is seen', rc == 1 and 'stands in CopyA and in CopyB' in o and 'UNREAD' not in o))
        os.utime(os.path.join(own[0][0], 'CopyA.olean'), (1, 1))
        with open(os.path.join(own[0][1][0], 'CopyA.lean'), 'x') as f:
            f.write('')
        rc, o = out([plant('Old.lean', 'CopyA')], tree())
        arms.append(('T8 an .olean older than its source is counted', rc == 0 and ', 1 older than their source,' in o))
    for label, good in arms:
        print('  %s %s' % ('PASS' if good else 'FAIL', label))
    n = sum(g for _, g in arms)
    print('olean_twice selftest: %d/%d' % (n, len(arms)))
    return 0 if n == len(arms) else 1


if __name__ == '__main__':
    if sys.argv[1:] == ['--selftest']:
        sys.exit(selftest())
    fs = [os.path.abspath(f) for f in sys.argv[1:]]
    if not fs or any(not (f.endswith('.lean') and os.path.isfile(f)) for f in fs):
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        sys.exit(2)
    sys.exit(main(fs))
