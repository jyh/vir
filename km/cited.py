#!/usr/bin/env python3
"""cited.py [names | LOG...]: every theorem that a results page of s4/ cites by name must have a `#print axioms` line, in km/Audit.lean or, for a theorem that
s4/DeflateAt.lean or s4/RouterAt.lean declares, in that file. Exit 0 iff so. With LOGs, each such theorem must also have its answer in one of them, and the union
of every answer to a name, in all the logs, no axiom outside propext, Classical.choice and Quot.sound; each log must carry `saltbuild EXIT=0`,
`saltbuild COUNTS err=0` and the line S4-KM that reads true (the compiler it was made over has the form `mop`, which only this tree's has), and no other
exit, count or S4-KM line. With `names`: print them, each with the file that declares it.
A name is a word in backquotes on a page s4/RESULTS-*.md that is the name, or the end of the name, of a theorem of these proofs' packages. Not seen: a theorem that a
page only describes, or names in other marks or inside a longer code span; one that only a PREDICTIONS page names. Nothing in CI runs this.
A declaration is a line that starts with `theorem` or `lemma`, after an attribute on the same line and any of the modifiers private, protected,
noncomputable, nonrec, unsafe and partial (a second read of #173 found `noncomputable theorem` unseen). An answer is a line `'name' depends on
axioms: [...]`, the list possibly over several lines, or `'name' does not depend on any axioms`, at the start of its line; a line that holds the words
`depends on` or `does not depend` anywhere else, or in another form (wrapped, unclosed, after `info: FILE:L:C: `), is refused.
Limits: the hash of the source file that a log names is not compared with the tree's, so an old log answers for a changed theorem; a cited theorem that is
deleted or renamed leaves the count silently; a theorem whose name holds `'`, an indented declaration, and a `#print axioms` inside a nested comment
are misread. An answer broken inside the two words (`depends` then `on` on the next line, `does not` then `depend`), spelled otherwise (`depends  on`,
a tab, another case) or a second answer on the same line is neither read nor refused; Lean prints the phrase as one literal (a read of #175, F3). The
net refuses any log that holds the words on any line, a text line or Lean's own `Aborting evaluation since the expression depends on the 'sorry' axiom`
included: it fails closed, and at its change (the same read, F4) the logs it newly refused each carried `saltbuild EXIT=1`, or were a controls'
output rather than a build's, so no log that passes the other checks was newly refused."""
import collections, os, re, sys
T = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
OWN = ('s4/DeflateAt.lean', 's4/RouterAt.lean')
DECL = r'(?:@\[[^\]]*\] *)?(?:(?:private|protected|noncomputable|nonrec|unsafe|partial) +)*(?:theorem|lemma) ([\w.₂₁]+)'
decl =collections.defaultdict(set)                 # last name part -> {(full name, file)}
for d in ('compiler', 'l1', 'l2', 'l3', 's3', 'k5', 'k7/K7', 'deflate', 'bridge', 's4'):
    for r, ds, fs in os.walk(f'{T}/{d}'):
        ds[:] = [x for x in ds if x not in ('.lake', 'logs', 'attempts', 'probes')]
        for f in fs:
            if f.endswith('.lean'):
                ns = []
                for l in open(f'{r}/{f}', encoding='utf-8'):
                    if m := re.match(r'namespace ([\w.]+)', l): ns.append(m[1])
                    elif (m := re.match(r'end ([\w.]+)', l)) and ns and ns[-1] == m[1]: ns.pop()
                    elif m := re.match(DECL, l):
                        full = '.'.join(ns + [m[1]]); decl[full.split('.')[-1]].add((full, os.path.relpath(f'{r}/{f}', T)))
cites = collections.defaultdict(set)
for f in sorted(os.listdir(f'{T}/s4')):
    if f.startswith('RESULTS-') and f.endswith('.md'):
        for x in re.findall(r'`([A-Za-z][\w.₂₁]*)`', open(f'{T}/s4/{f}', encoding='utf-8').read()):
            for full, path in decl.get(x.split('.')[-1], ()):
                if full == x or full.endswith('.' + x):
                    cites[full, path].add(f)
rows = sorted((path, full) for full, path in cites)
if sys.argv[1:] == ['names']:
    for r in rows:
        print(*r, sep='\t')
    sys.exit(0)


def asks(path):
    """The names whose axioms a Lean file prints. A line inside a block comment does not count."""
    return set(re.findall(r'^#print axioms (\S+)', re.sub(r'/-.*?-/', '', open(f'{T}/{path}', encoding='utf-8').read(), flags=re.S), flags=re.M))


printed = {p: asks(p) for p in ('km/Audit.lean', *OWN)}
bad = [f'no print: {full} ({path})' for path, full in rows if full not in printed[path if path in OWN else 'km/Audit.lean']]
if sys.argv[1:]:
    got = collections.defaultdict(set)              # name -> the union of the axioms of EVERY answer to it, in every log
    for p in sys.argv[1:]:
        text = open(p, encoding='utf-8').read()
        # a log counts only if its build ended well and it shows the compiler it was made over (km/Audit.lean's probe)
        # every such line must be good, and there must be one: a bad line beside a good one is refused (a non-author read of #173, N5)
        ex = re.findall(r'^saltbuild EXIT=(.*)$', text, flags=re.M)
        if not ex or any(x != '0' for x in ex):
            bad.append(f'log without saltbuild EXIT=0 as its only exit: {p}')
        er = re.findall(r'^saltbuild COUNTS err=(\S*) ', text, flags=re.M)
        if not er or any(x != '0' for x in er):
            bad.append(f'log without saltbuild COUNTS err=0 as its only count: {p}')
        km = re.findall(r'^S4-KM .*$', text, flags=re.M)
        if not km or any(x != 'S4-KM the code form VIRC.WCode.mop is in this compiler: true' for x in km):
            bad.append(f'log without the S4-KM line that reads true as its only S4-KM line (not made over this tree\'s compiler, or not shown): {p}')
        # an answer's list holds no quote and no bracket, so an unclosed one cannot run on into the next answer
        dep = re.findall(r"^'(\S+)' depends on axioms: \[([^\]\['`]*)\]", text, flags=re.M)
        nodep = re.findall(r"^'(\S+)' does not depend on any axioms$", text, flags=re.M)
        for n, a in dep:
            got[n] |= set(filter(None, re.split(r',\s*', a)))
        for n in nodep:
            got[n] |= set()
        # a second read of #173: a wrapped answer was skipped while another log answered the name; a read of #174 (F7): so was one in the build tool's
        # `info: FILE:L:C: 'name' depends on axioms` form. Every line that holds an answer's words, wherever on the line, must be an answer read;
        # the words are `depends on` and `does not depend`, so that an answer broken after them is counted too (its round-2 read, a NOTE).
        heads = re.findall(r"^.*(?:depends on|does not depend).*$", text, flags=re.M)
        if len(heads) != len(dep) + len(nodep):
            bad.append(f'answers not in the form read: {len(heads) - len(dep) - len(nodep)} in {p}')
    bad += [f'no answer in the logs: {full} ({path})' for path, full in rows if full not in got]
    bad += [f'axioms {sorted(a)}: {n}' for n, a in got.items() if a - {'propext', 'Classical.choice', 'Quot.sound'}]
own = sum(path in OWN for path, full in rows)
print(f'cited {len(rows)}: {own} declared in the two s4 files, {len(rows) - own} elsewhere; {len(sys.argv) - 1} logs read; wrong {len(bad)}', *bad, sep='\n  ')
sys.exit(1 if bad else 0)
