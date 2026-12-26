#!/usr/bin/env python3
"""fresh_build.py: what a build from a fresh clone has to build and print (condition 6 of STUDY-SUMMARY.md).

  python3 -I tools/fresh_build.py list          the modules that hold the listed theorems and those of STUDY-OVERFLOW.tsv, one a line
  python3 -I tools/fresh_build.py write DIR     one Lean file for each of these modules: it prints the axioms of its theorems, and of a planted `sorry`
  python3 -I tools/fresh_build.py score DIR     reads DIR/*.out, the output of each file: what each theorem rests on
  python3 -I tools/fresh_build.py --selftest

Run from this folder. The workflow .github/workflows/fresh-build.yml calls the three in this order, with `lake build` and `lake env lean` between them.
`score` ends with 0 only if every file of `write` has an output, each output names each of its theorems exactly once and nothing else but the control,
no theorem rests on an axiom beyond propext, Classical.choice and Quot.sound, and the control of each file rests on sorryAx.
The workflow adds an error line to an output whose Lean did not end with 0 (since the first run, whose log has no such end).
One file a module, because some modules of the layer declare the same name and cannot be imported together.

WHAT IT DOES NOT SAY: that a statement says what the page says of it; that the C, clang and our translator give the terms that the Lean files hold
(those files are in the tree, as text); that the modules which none of these theorems needs build at all; that the lists are whole: a line lost from a list is lost here too, and "N of N" is said of what
is left (the first run: 107); that an axiom of an imported module would be printed: the control of each file is a `sorry` in that same file.
"""
import os, re, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import study_cost, study_overflow  # noqa: E402

DECL = re.compile(r"theorem ([\w']+)")


def full(root, module, name):
    """the full name of the theorem, from the `namespace` and `section` lines above it"""
    stack, at = [], []
    for l in study_overflow.slurp(os.path.join(root, *module.split('.')) + '.lean').split('\n'):
        m = re.match(r'(namespace|section|noncomputable section|mutual|end)\b\s*([\w.]*)', l)
        if m and m[1] == 'end':
            if stack:
                stack.pop()
        elif m:
            stack.append(m[2] if m[1] == 'namespace' else '')
        else:
            d = DECL.match(l)
            if d and d[1] == name:
                at.append('.'.join([s for s in stack if s] + [name]))
    if len(at) != 1:
        raise SystemExit('REFUSED: %s is declared %d times in %s' % (name, len(at), module))
    return at[0]


def population(root):
    """{module: [full names]}"""
    pairs = []
    for l in study_cost.LISTS:
        for r in study_overflow.slurp(os.path.join(root, l)).split('\n'):
            c = r.split('\t')
            if len(c) > 2 and not r.startswith('#') and c[0] != 'layer':
                pairs.append((c[2].rsplit(':', 1)[0].split('/', 1)[1][:-5].replace('/', '.'), c[1]))
    pairs += [(m, n) for _, n, m in study_cost.EXTRA]
    bad, table = study_overflow.rows(study_overflow.slurp(os.path.join(root, 'STUDY-OVERFLOW.tsv')))
    if bad:
        raise SystemExit('REFUSED: ' + bad[0])
    pairs += [(r['module'], r['theorem']) for r in table]
    out = {}
    for m, n in pairs:
        out.setdefault(m, []).append(full(root, m, n))
    names = [n for ns in out.values() for n in ns]
    if len(names) != len(set(names)) or not names:
        raise SystemExit('REFUSED: a theorem twice, or none')
    return out


def write(root, d):
    pop = population(root)
    os.mkdir(d)
    for m, ns in pop.items():
        with open(os.path.join(d, m + '.lean'), 'x', encoding='utf-8') as h:
            h.write('import %s\ntheorem control_sorry : (1 : Nat) = 2 := sorry\n#print axioms control_sorry\n%s' % (m, ''.join('#print axioms %s\n' % n for n in ns)))
    return '%d files, %d theorems' % (len(pop), sum(map(len, pop.values())))


def score(root, d):
    pop, bad, good = population(root), [], 0
    for m, ns in pop.items():
        p = os.path.join(d, m + '.out')
        if not os.path.exists(p):
            bad.append(m + ': no output')
            continue
        t = study_overflow.slurp(p)
        got = [(a, set(re.split(r'[,\s]+', b.strip())) if b.strip() else set()) for a, b in re.findall(r"'([^\s]+)' depends on axioms: \[([^\]]*)\]", t)]
        got += [(a, set()) for a in re.findall(r"'([^\s]+)' does not depend on any axioms", t)]
        if ('control_sorry', {'sorryAx'}) not in got:
            bad.append(m + ': the control does not rest on sorryAx alone')
        names = [a for a, _ in got if a != 'control_sorry']
        if sorted(names) != sorted(ns):
            bad.append('%s: names %d theorems, not its %d once each' % (m, len(names), len(ns)))
        for a, ax in got:
            if a != 'control_sorry' and ax - study_overflow.THREE:
                bad.append('%s rests on %s' % (a, ' '.join(sorted(ax - study_overflow.THREE))))
        if re.search(r'error[:(]', t):
            bad.append(m + ': an error line')
        good += sum(1 for n in ns if (n in names))
    return bad, '%d of %d theorems printed, in %d files; %d faults' % (good, sum(map(len, pop.values())), len(pop), len(bad))


def selftest():
    three = '[propext,\n Classical.choice, Quot.sound]'
    lean = 'namespace N\nsection\ntheorem %s : True := trivial\nend\nend N\n'
    ctl = "x.lean:3:0: info: 'control_sorry' depends on axioms: [sorryAx]\n"
    line = "info: 'N.%s' depends on axioms: %s\n"
    arms = [('as it is', {}, 0), ('no output', {'A': None}, 1), ('an empty output', {'A': ''}, 2), ('the control is gone', {'A': line % ('a', three)}, 1),
            ('the control rests on nothing', {'A': ctl.replace('depends on axioms: [sorryAx]', 'does not depend on any axioms') + line % ('a', three)}, 1),
            ('a theorem rests on sorryAx', {'A': ctl + line % ('a', '[propext, sorryAx]')}, 1), ('a theorem rests on nothing', {'A': ctl + "'N.a' does not depend on any axioms\n"}, 0),
            ('another theorem in its place', {'A': ctl + line % ('b', three)}, 1), ('named twice', {'A': ctl + line % ('a', three) * 2}, 1), ('an error line', {'A': ctl + line % ('a', three) + 'x.lean:4:0: error: y\n'}, 1)]
    bad = 0
    for name, change, want in arms:
        with tempfile.TemporaryDirectory() as r:
            tops = ['A', 'B', 'C', 'E', 'O']
            for m, n in zip(tops, 'abcdo'):
                with open(os.path.join(r, m + '.lean'), 'w', encoding='utf-8') as h:
                    h.write(lean % (study_cost.EXTRA[0][1] if m == 'E' else n))
            for l, m, n in zip(study_cost.LISTS, 'ABC', 'abc'):
                with open(os.path.join(r, l), 'w', encoding='utf-8') as h:
                    h.write('layer\tname\tdecl\nb\t%s\tbrownfield/%s.lean:3\n' % (n, m))
            with open(os.path.join(r, 'STUDY-OVERFLOW.tsv'), 'w', encoding='utf-8') as h:
                h.write('\t'.join(study_overflow.COLS) + '\n' + '\t'.join(['p', 'on', 'one', 'o', 'O', 'x', 'R.md', 's']) + '\n')
            keep, study_cost.EXTRA[:] = list(study_cost.EXTRA), [('x', study_cost.EXTRA[0][1], 'E')]
            try:
                d = os.path.join(r, 'out')
                said = write(r, d)
                for m, ns in population(r).items():
                    t = change.get(m, ctl + ''.join("'%s' depends on axioms: %s\n" % (n, three) for n in ns))
                    if t is not None:
                        with open(os.path.join(d, m + '.out'), 'w', encoding='utf-8') as h:
                            h.write(t)
                got, _ = score(r, d)
            finally:
                study_cost.EXTRA[:] = keep
        ok = len(got) == want and said == '5 files, 5 theorems'
        bad += not ok
        print('%s %s: %d faults%s' % ('ok ' if ok else 'BAD', name, len(got), '' if ok else ', want %d: %r, %s' % (want, got, said)))
    print('selftest: %d arms, %d bad' % (len(arms), bad))
    return 1 if bad else 0


def main(a):
    if a == ['--selftest']:
        return selftest()
    if a == ['list']:
        print('\n'.join(population('.')))
        return 0
    if len(a) == 2 and a[0] == 'write':
        print(write('.', a[1]))
        return 0
    if len(a) == 2 and a[0] == 'score':
        bad, said = score('.', a[1])
        print('\n'.join(['FAULT ' + b for b in bad] + [said]))
        return 1 if bad else 0
    print(__doc__.split('\n\n')[1])
    return 64


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
