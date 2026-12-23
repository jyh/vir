#!/usr/bin/env python3
"""mk_sudo_b1_x86j_s5.py — STATUS-vir row 774 (PREDICTIONS-SUDO-B1-X86J-3): the CLOSED x86 witness and main side of the HARDENED
agent-written sudo fix B1, as S2B/X86WitBj.lean, DERIVED from row 745's X86WitUnj.lean (read, never edited), never retyped:

usage: python3 -I tools/mk_sudo_b1_x86j_s5.py (--dry-run DIR | --objects | --mutants)   (run from brownfield/; outputs 'x')

X86WitBj is a DELTA that imports X86WitUnj: p2's code facts, run and main side (the versions theorem's second conjunct) and the
machine (X86WitSt/X86WitSf's store, laySc, cpuSt, driverCall_st; X86WitZj's hbyteZ; X86WitUn's source facts) are reused. Its text
is X86WitUnj's p1 CHUNKS (each declaration with its `set_option … in` prefix and docstring; a chunk is selected when it names a
`…Upj` token, `unesc_p1_x86j_value` or `unesc_item5_x86j`) under, in order: the closed/main names
`unesc_p1_x86j_value_closedUpj`/`…_mainUpj` → `unesc_b1_x86j_value_closedBj`/`…_mainBj`; `unesc_p1_x86j_value` →
`unesc_b1_x86j_value`; `unesc_item5_x86j` → `unesc_versions_b1_x86j`; `Γpj` → `Γbj`; the substring `Upj` → `Bj`. Then the listed
edits (each count asserted): ` noBugUn` dropped (B1's two theorems have no `hnb : NoBug` binder: 3 uses), p1's exact code byte count
453625 → 488554 (B1's, measured by bf-691 before the pin), the main side's docstring. The template's four section headers are
replaced by B1's (each anchor asserted).
Mutants (attempts/): X86WitBjMutC.lean (R1: bytesBj_eq at p1's 453625, the count NOT re-derived) and X86WitBjMutF.lean (R2:
okBj's fuel 2000 → 154, one below bf-691's least no-RES fuel 155). Each red's predicted site is printed from the mutant's text.
Checks (refuse): every count above; no `Upj`, `Γpj`, `noBug`, `unesc_p1`, `unesc_item5` token in the output.
LIMITS: text, not elaboration; whether the output builds is the build's question."""
import os
import re
import sys

S = 'Brownfield/S2B'
IDC = "A-Za-z0-9_'Ͱ-Ͽ₀-₟"
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")
DECL = ('theorem ', 'def ', 'example')
HEADERS = {
    "/-! ### the code facts: p2 `eTyUj 4 1` (Un), p1 `eTyUpj 4 1` (Up), m2 `eTyMj 4` (Um) -/":
        "/-! ### the code facts: B1 `eTyBj 4 1` (X86WitUnj's p1 sections under renames; the exact byte count measured, bf-691) -/",
    "/-! ### the three source runs' finishes by evaluation -/":
        "/-! ### B1's source run's finish by evaluation (at X86WitUnj's fuel NUnj) -/",
    "/-! ### the seven theorems at every closed argument (harness/headline_apps.py reads a library `example`) -/":
        "/-! ### B1's two x86 theorems at every closed argument (harness/headline_apps.py reads a library `example`) -/",
    "/-! ### per term: the closed application, the walk from the word run's start, the main side -/":
        "/-! ### the closed application, the walk from the word run's start, the main side -/",
}


def die(msg):
    raise SystemExit('mk_sudo_b1_x86j_s5: REFUSED, ' + msg)


def rep(s, old, new, n, what):
    if s.count(old) != n:
        die('%s: %r occurs %d times, expected %d' % (what, old[:70], s.count(old), n))
    print('   %s: %d' % (what, n))
    return s.replace(old, new)


def chunks(body):
    """Split at declaration starts; `set_option … in` lines and a docstring attach to the declaration they precede."""
    out, cur, has_decl = [], [], False
    for line in body.split('\n'):
        prefix = line.startswith('set_option ') or line.startswith('/-- ')
        start = line.startswith(DECL) or line.startswith('/-! ') or line.startswith('end ') or line.startswith('#')
        if (prefix or start) and has_decl:
            out.append(cur)
            cur, has_decl = [], False
        cur.append(line)
        if start:
            has_decl = True
    out.append(cur)
    return ['\n'.join(c) for c in out]


def site(text, decl):
    lines = text.split('\n')
    i = next(j for j, l in enumerate(lines) if l.startswith('theorem %s ' % decl))
    j = i if 'decide' in lines[i] else i + 1
    return (j + 1, lines[j].index('decide'))


def main(argv):
    mode = [a for a in ('--dry-run', '--objects', '--mutants') if a in argv]
    if len(mode) != 1:
        die('give exactly one of --dry-run DIR, --objects, --mutants')
    t = open(os.path.join(S, 'X86WitUnj.lean'), encoding='utf-8').read()
    body = t[t.index('-/\n') + 3:]
    body = body[body.index('open Brownfield.S2BX\n') + len('open Brownfield.S2BX\n'):body.index('\nend Brownfield.S2BXJ\n')]
    sel, heads = [], 0
    for c in chunks(body):
        first = c.lstrip('\n').split('\n')[0]
        if first.startswith('/-! '):
            if first not in HEADERS:
                die('unknown section header %r' % first)
            sel.append(HEADERS[first] + c.lstrip('\n')[len(first):])
            heads += 1
        elif re.search(r'Upj|unesc_p1_x86j_value|unesc_item5_x86j', c):
            sel.append(c)
    if heads != 4:
        die('%d section headers, expected 4' % heads)
    print('   chunks selected: %d (plus the 4 headers)' % (len(sel) - 4))
    x = '\n'.join(sel)
    for old, new in (('unesc_p1_x86j_value_closedUpj', 'unesc_b1_x86j_value_closedBj'),
                     ('unesc_p1_x86j_value_mainUpj', 'unesc_b1_x86j_value_mainBj'),
                     ('unesc_p1_x86j_value', 'unesc_b1_x86j_value'), ('unesc_item5_x86j', 'unesc_versions_b1_x86j'),
                     ('Γpj', 'Γbj')):
        pat = re.compile(r"(?<![%s])%s(?![%s])" % (IDC, re.escape(old), IDC))
        n = len(pat.findall(x))
        if n == 0:
            die('rename %s matched nothing' % old)
        print('   rename %s -> %s: %d' % (old, new, n))
        x = pat.sub(new, x)
    print('   substring Upj -> Bj: %d' % x.count('Upj'))
    x = x.replace('Upj', 'Bj')
    x = rep(x, ' noBugUn', '', 3, 'noBugUn dropped')
    x = rep(x, ') = 453625 := by', ') = 488554 := by', 1, "p1's byte count -> B1's (bf-691)")
    x = rep(x, "p1's x86 run at \"a\" (off the bug) reaches `done`, words VRel-related to vT.",
            "B1's x86 run at \"a\" reaches `done`, words VRel-related to vT (no domain clause).", 1, 'main docstring')
    for bad in ('Upj', 'Γpj', 'noBug', 'NoBug', 'unesc_p1', 'unesc_item5'):
        left = sorted({w for w in TOK.findall(x) if bad in w})
        if left:
            die('the output keeps %s' % left)
    out = ('/-\n  STATUS-vir row 774 (PREDICTIONS-SUDO-B1-X86J-3): the CLOSED x86 witness of the HARDENED agent-written sudo fix B1 at\n'
           '  row 744\'s input (fr = p0Z holds "a" packed as one argument, ua = pbSc the 16-cell zero region, size = 4, k = 1, on\n'
           '  X86WitSt\'s machine): `unesc_b1_x86j_value` and `unesc_versions_b1_x86j` (B1 and p2) at every closed argument, B1\'s closed\n'
           '  application, its walk and its main side. A DELTA on X86WitUnj (imported): p2\'s facts, run and main side and the machine are\n'
           '  reused. GENERATED by tools/mk_sudo_b1_x86j_s5.py from X86WitUnj\'s p1 sections under renames, B1 having no `NoBug`\n'
           '  binder; the exact code byte count 488,554 measured before the pin (bf-691). Never retyped.\n-/\n'
           'import Brownfield.S2B.X86WitUnj\nimport Brownfield.S2B.X86Bj\nimport Brownfield.S2B.Item5X86Bj\n\n'
           'namespace Brownfield.S2BXJ\nopen VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD\n'
           'open Brownfield.SD (Seg joinS)\nopen Brownfield.SU (allU)\nopen Brownfield.S2BX\n'
           + x.rstrip('\n') + '\n\nend Brownfield.S2BXJ\n\n'
           '#check @Brownfield.S2BXJ.unesc_b1_x86j_value_mainBj\n#print axioms Brownfield.S2BXJ.bytesBj_eq\n'
           '#print axioms Brownfield.S2BXJ.unesc_b1_x86j_value_closedBj\n#print axioms Brownfield.S2BXJ.okBj\n'
           '#print axioms Brownfield.S2BXJ.unesc_b1_x86j_value_mainBj\n')
    muts = {'X86WitBjMutC': rep(out, ') = 488554 := by', ') = 453625 := by', 1, 'R1'),
            'X86WitBjMutF': rep(out, '.2 2000 s0Bj = true', '.2 154 s0Bj = true', 1, 'R2')}
    print('X86WitBjMutC (R1): predicted ONE error at :%d:%d' % site(muts['X86WitBjMutC'], 'bytesBj_eq'))
    print('X86WitBjMutF (R2): predicted ONE error at :%d:%d' % site(muts['X86WitBjMutF'], 'okBj'))
    for k, v in [('X86WitBj', out)] + list(muts.items()):
        print('   %s: %d lines, %d B' % (k, v.count('\n'), len(v.encode('utf-8'))))
    if '--dry-run' in argv:
        d = argv[argv.index('--dry-run') + 1]
        writes = [(os.path.join(d, k + '.lean'), v) for k, v in [('X86WitBj', out)] + list(muts.items())]
    elif '--objects' in argv:
        writes = [(os.path.join(S, 'X86WitBj.lean'), out)]
    else:
        writes = [(os.path.join('attempts', k + '.lean'), v) for k, v in muts.items()]
    for path, v in writes:
        with open(path, 'x', encoding='utf-8') as f:
            f.write(v)
        print('mk_sudo_b1_x86j_s5: wrote %s' % path)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
