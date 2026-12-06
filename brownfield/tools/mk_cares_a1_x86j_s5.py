#!/usr/bin/env python3
"""mk_cares_a1_x86j_s5.py — STATUS-vir row 771 stage 2b (PREDICTIONS-CARES-A1-X86J-3): the HARDENED A1 count's CLOSED x86 witness
and MAIN side, and the same for A1's x86 version theorem, as four files DERIVED from 1.11.0's (row 735 4b/4c, row 739 V2/V3), never
retyped:

usage: python3 -I tools/mk_cares_a1_x86j_s5.py (--dry-run DIR | --objects | --mutants)   (run from brownfield/; every output 'x')
  --dry-run DIR  the four objects and the three mutants into DIR (a scratch directory, never a tree path)
  --objects      the four objects into Brownfield/S2B/
  --mutants      the three mutants into attempts/

  * X86WitKA1j from S2B/X86WitKj.lean (row 735 4b): stage 1's token rules (tools/mk_cares_a1_x86j_s123.py's EXPLICIT list and the
    `Kj`/`kj` substrings, loaded by path) plus `hKZk` -> `hKA1Zk` and the count's three x86j names -> their `_a1_` names; CK's
    `cntK` open -> CRA1's. The store, layout, CPU and driver call stay X86WitZv's: A1's needs (7, [10]) fit layZ.bufN 64 and its
    stub head is 35 bytes = layZ.stubRet - base0 (measured, bf-686).
  * X86MainKA1j from S2B/X86MainKj.lean (row 735 4c): the same rules; the comparison `#eval` re-aimed from the PLAIN 1.11.0 count
    (TypedKv) to the HARDENED one (TypedKj; X86MainKj reads 123), since A1's difference is block 8, not the poison statements.
  * X86WitEA1j, a DELTA on S2B/X86WitEj.lean (row 739 V2, IMPORTED, not copied): A1 changes only the count, so the store, the
    layouts, the writers' and the size's code facts and finishing runs are X86WitEj's and X86WitZj's. Its text: `roomK`'s line
    under renames (A1's room at "a" is LQ), and the template's `example` and `closedV` blocks as tools/mk_cares_versions_wit_j.py
    DERIVES them (row 739's derivation, called, not re-typed; CONTROL: filled with row 739's own arguments, both blocks occur in
    X86WitEj.lean byte for byte), filled with `cares_versions_a1_x86j`'s argument list PARSED from its own statement
    (Item5X86EA1j) by row 727's rule: row 739's tables with `hoff` gone, `hK` at hKA1Zk, conjunct 1 at X86WitKA1j's code facts
    and run, conjunct 2's room at roomKA1; rc 2 on a binder the tables lack or a table entry the statement lacks.
  * X86MainEA1j, a DELTA on S2B/X86MainEj.lean (row 739 V3, imported): X86MainEj's `s0Wj`, `okWj`, mainV and writer `#eval`
    texts under renames (the writer in A1's room; conjunct 1 by X86MainKA1j's okKA1j; okZj and okEj reused).
Mutants (the backward reds; each site printed from the mutant's own text, Lean's columns = codepoints):
  R1 attempts/X86WitKA1jMutB.lean: hKA1Zk's bound `2 ^ 31` -> `3` (cntA1 at "a" is 3): its `decide` and every use.
  R2 attempts/X86MainKA1jMutF.lean: okKA1j's fuel 1000 -> 100 (bf-686: A1's least no-RES fuel at layZ is 101).
  R3 attempts/X86MainEA1jMutF.lean: okWA1j's fuel 2000 -> 647 (row 739 V3 reads the writer's stop at 647 in room 3).
Checks (refuse): every listed edit's count; no `Kj`/`kj` token outside the named survivors, no `cntK`, `hKZk`, `hoff`,
`cares_count_x86j`, `TypedKv` in any object.
LIMITS: text, not elaboration; whether the outputs build is the build's question."""
import importlib.util
import os
import re
import sys

S = 'Brownfield/S2B'
HERE = os.path.dirname(os.path.abspath(__file__))
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+")


def load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


A = load('a1s123', 'mk_cares_a1_x86j_s123.py')
G = A.G
W = load('vwitj', 'mk_cares_versions_wit_j.py')


def die(msg):
    raise SystemExit('mk_cares_a1_x86j_s5: REFUSED, ' + msg)


def body(path):
    t = open(path, encoding='utf-8').read()
    return t[t.index('-/\n') + 3:]


def cut(t, start, end, what):
    if t.count(start) != 1:
        die('%s: start anchor occurs %d times' % (what, t.count(start)))
    i = t.index(start)
    j = t.index(end, i)
    return t[i:j]


def fill(src, thm, shared, conj, common):
    """Row 727's rule (tools/mk_cares_versions_wit_j.py main): each explicit binder of `thm` mapped to its closed term."""
    m = re.search(r'^theorem %s (.*?) :\n    \(\(∀' % re.escape(thm), src, re.M | re.S)
    if not m:
        die('%s not found' % thm)
    bad, used, args = [], set(), []
    for op, names, _, _ in W.g.binders(m.group(1)):
        if op != '(':
            continue
        for n in names:
            k = n[-1] if n[-1] in conj else None
            base = n[:-1] if k else n
            t = shared.get(n) if k is None else (common.get(base) or conj[k].get(base))
            if t is None:
                bad.append('no closed term for %s' % n)
                continue
            used.add((k, base))
            args.append(t)
    for k, d in conj.items():
        for base in d:
            if base != '_impl' and (k, base) not in used:
                bad.append('table entry %s%s is not a binder' % (base, k))
    for n in shared:
        if (None, n) not in used:
            bad.append('shared entry %s is not a binder' % n)
    if bad:
        print('mk_cares_a1_x86j_s5: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        sys.exit(2)
    impl = ['(ilen%s := ilen15) (base%s := base0) (C%s := %s) (p%s := %s) (Ly%s := %s) (cpu%s := %s)'
            % (k, k, k, d['_impl'][0], k, d['_impl'][1], k, d['_impl'][2], k, d['_impl'][3]) for k, d in conj.items()]
    print('   %s: %d explicit arguments' % (thm, len(args)))
    return ' '.join(args) + '\n    ' + '\n    '.join(impl)


def sites(text, decl, token=None):
    """(line, col) of `decide` on the line declaring `decl`, then of every use of `token` outside its own declaration line, a
    `#print`/`#check` line, a comment or a docstring line (one line each, by layout)."""
    lines = text.split('\n')
    out = []
    i = next(j for j, l in enumerate(lines) if l.startswith('theorem %s ' % decl))
    out.append((i + 1, lines[i].index('decide')))
    if token:
        pat = re.compile(r"(?<![%s])%s(?![%s])" % (G.IDC, re.escape(token), G.IDC))
        inblock = False
        for j, l in enumerate(lines):
            if inblock:                       # inside a block comment or docstring (`/-` … `-/`, by layout)
                inblock = '-/' not in l
                continue
            if l.lstrip().startswith('/-'):
                inblock = '-/' not in l[l.index('/-') + 2:]
                continue
            if j == i or l.startswith('#') or l.lstrip().startswith('--'):
                continue
            out += [(j + 1, mm.start()) for mm in pat.finditer(l)]
    return out


def main(argv):
    mode = [a for a in ('--dry-run', '--objects', '--mutants') if a in argv]
    if len(mode) != 1:
        die('give exactly one of --dry-run DIR, --objects, --mutants')
    # ---------- the count: X86WitKA1j and X86MainKA1j, token-rule twins of row 735's ----------
    out = {'WitK': body(os.path.join(S, 'X86WitKj.lean')), 'MainK': body(os.path.join(S, 'X86MainKj.lean'))}
    out['WitK'] = G.rep(out['WitK'], [
        ('open Brownfield.CK (cntK)\n', 'open Brownfield.CRA1 (cntK)\n', 1),
        ('/-- The count\'s domain premise at "a" (cntK is 3 there).', '/-- A1\'s count\'s domain premise at "a" (cntK is 3 there).', 1),
    ], 'WitK')
    extra = [('hKZk', 'hKA1Zk'), ('cares_count_x86j_value', 'cares_count_a1_x86j_value'),
             ('cares_count_x86j_runK', 'cares_count_a1_x86j_runK'), ('cares_count_x86j_closedK', 'cares_count_a1_x86j_closedK'),
             ('cares_count_x86j_mainK', 'cares_count_a1_x86j_mainK')]
    for old, new in A.EXPLICIT + extra:
        if any(re.search(r"(?<![%s])%s(?![%s])" % (G.IDC, re.escape(old), G.IDC), t) for t in out.values()):
            out = G.seg_sub(out, old, new)
    for old, new in (('Kj', 'KA1j'), ('kj', 'ka1j')):
        n = sum(t.count(old) for t in out.values())
        out = {k: t.replace(old, new) for k, t in out.items()}
        print('   substring %s -> %s: %d' % (old, new, n))
    out['MainK'] = G.rep(out['MainK'], [
        ('import Brownfield.S2B.TypedKv\n', 'import Brownfield.S2B.TypedKj\n', 1),
        ("-- the PLAIN count's stop index from the same start state (TypedKv's term), for the poison statements' cost\n",
         "-- 1.11.0's HARDENED count's stop index from the same start state (TypedKj's term; X86MainKj reads 123): A1 has no block 8\n",
         1),
        ('(lower2T Γk eTyK [])', '(lower2T Γkj eTyKj [])', 3),
        ('/-- G\'s start state for the hardened count at "a". -/', '/-- G\'s start state for A1\'s hardened count at "a". -/', 1),
        ("At \"a\" the hardened compiled count's x86 run", "At \"a\" A1's hardened compiled count's x86 run", 1),
    ], 'MainK')
    # ---------- the versions: X86WitEA1j and X86MainEA1j, deltas on row 739's ----------
    tplE = W.derive(open(os.path.join(HERE, 'X86WitEv.lean.template'), encoding='utf-8').read())
    ex = cut(tplE, '/-- The ground (harness/headline_apps.py', '/-- **cares_versions_x86j_closedV.**', 'example')
    cv = cut(tplE, '/-- **cares_versions_x86j_closedV.**', '\nend Brownfield.S2BXJ\n', 'closedV') + '\n'
    room = cut(tplE, 'theorem roomK : ', '\n', 'roomK') + '\n'
    witEj = open(os.path.join(S, 'X86WitEj.lean'), encoding='utf-8').read()
    item5j = open(os.path.join(S, 'Item5X86Ej.lean'), encoding='utf-8').read()
    argsJ = fill(item5j, 'cares_versions_x86j', W.SHARED, W.CONJ, W.COMMON)
    for blk, what in ((ex, 'example'), (cv, 'closedV'), (room, 'roomK')):
        if blk.count('@@ARGS@@') != (0 if what == 'roomK' else 1) or blk.replace('@@ARGS@@', argsJ) not in witEj:
            die('CONTROL: the derived %s block, filled with row 739\'s arguments, is not in X86WitEj.lean' % what)
    print('   CONTROL: example, closedV and roomK blocks, filled with row 739\'s arguments, occur in X86WitEj.lean')
    shared = {k: v for k, v in W.SHARED.items() if k != 'hoff'}
    shared['hK'] = 'hKA1Zk'
    conj = dict(W.CONJ)
    conj['₁'] = dict(W.ZSIDE, hbytes='hbytesKA1j', hNm='needMainKA1j', hNt='needTblKA1j', hcanon='hcanonKA1j', hstub='stubKA1j',
                     _impl=('CKA1j', 'PKA1j', 'layZ', 'cpuZ'))
    conj['₂'] = {k: (v.replace('roomK)', 'roomKA1)') if isinstance(v, str) else v) for k, v in W.CONJ['₂'].items()}
    item5a1 = open(os.path.join(S, 'Item5X86EA1j.lean'), encoding='utf-8').read()
    argsA1 = fill(item5a1, 'cares_versions_a1_x86j', shared, conj, W.COMMON)
    if argsA1.count('roomKA1') != 3 or 'roomK ' in argsA1 or 'roomK)' in argsA1 or 'hoff' in argsA1:
        die('A1 argument list: roomKA1 %d times' % argsA1.count('roomKA1'))
    e = {'ex': ex.replace('@@ARGS@@', argsA1), 'cv': cv.replace('@@ARGS@@', argsA1), 'room': room}
    for old, new in (('cares_versions_x86j_closedV', 'cares_versions_a1_x86j_closedV'),
                     ('cares_versions_x86j', 'cares_versions_a1_x86j'), ('roomK', 'roomKA1'), ('cntK', 'cntA1')):
        e = G.seg_sub(e, old, new)
    e['cv'] = G.rep(e['cv'], [
        ('h.1.1 aK (run₂ NJ cK).2 wK stepsK evK', 'h.1.1 aKA1j (run₂ NKA1j cKA1j).2 wKA1j stepsKA1j evKA1j', 1),
        ("Row 722's version corollary at \"a\", each conjunct at its own finishing run: no hypothesis.",
         "Row 762's version theorem (A1) at x86 over the HARDENED programs, at \"a\",\n    each conjunct at its own finishing "
         "run: no hypothesis. Conjunct 1 is X86WitKA1j's count; 2-4 are X86WitEj's and X86WitZj's.", 1),
    ], 'closedV')
    witE = ('/-\n  STATUS-vir row 771 stage 2b (PREDICTIONS-CARES-A1-X86J-3): a CLOSED witness of `cares_versions_a1_x86j` (the version\n'
            '  theorem at x86 for the HARDENED agent-written fix A1 and 1.12.0) at the name "a", as row 739 V2 witnessed 1.11.0\'s. A1\n'
            '  changes only the count, so this file is a DELTA on X86WitEj (imported): its store, layouts, the writers\' and the size\'s\n'
            '  code facts and finishing runs are reused; conjunct 1 is X86WitKA1j\'s. GENERATED by tools/mk_cares_a1_x86j_s5.py: roomKA1\n'
            '  and the `example`/`closedV` blocks are row 739\'s derived text (tools/mk_cares_versions_wit_j.py) under renames, the\n'
            '  argument lists parsed from `cares_versions_a1_x86j`\'s own binders. Never retyped.\n-/\n'
            'import Brownfield.S2B.X86WitEj\nimport Brownfield.S2B.X86WitKA1j\nimport Brownfield.S2B.Item5X86EA1j\n\n'
            'namespace Brownfield.S2BXJ\nopen Brownfield.S2BX\nopen VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB\n'
            'open Brownfield.SL (NoZ)\nopen Brownfield.CRA1 (cntA1)\nopen Brownfield.SU (bsR)\nopen Brownfield.CS (enc)\n'
            'open Brownfield.CP (labsLt)\n\n'
            '/-- A1\'s room at "a" is the output region\'s length LQ (cntA1 is 3 there): row 739\'s `roomK` at A1\'s count. -/\n'
            + e['room'] + '\n' + e['ex'] + e['cv'].rstrip('\n') + '\n\nend Brownfield.S2BXJ\n\n'
            '#check @Brownfield.S2BXJ.cares_versions_a1_x86j_closedV\n#print axioms Brownfield.S2BXJ.roomKA1\n'
            '#print axioms Brownfield.S2BXJ.cares_versions_a1_x86j_closedV\n')
    me = body(os.path.join(S, 'X86MainEj.lean'))
    m = {'s0': cut(me, 'def s0Wj : ', '\ndef s0Ej', 's0Wj') + '\n',
         'ok': cut(me, 'theorem okWj : ', '\n', 'okWj') + '\n',
         'mv': cut(me, '/-- **cares_versions_x86j_mainV.**', '\n#eval', 'mainV') + '\n',
         'ev': cut(me, '#eval (List.range 2001).find? (fun j => (stepW (lower2T Γwj eTyWj []).2 (runWS (lower2T Γwj eTyWj []).2 j s0Wj))',
                   '\n', 'eval') + '\n'}
    for old, new in (('s0Wj', 's0WA1j'), ('okWj', 'okWA1j'), ('okKj', 'okKA1j'), ('cntK', 'cntA1'),
                     ('cares_versions_x86j_mainV', 'cares_versions_a1_x86j_mainV'),
                     ('cares_versions_x86j_closedV', 'cares_versions_a1_x86j_closedV')):
        m = G.seg_sub(m, old, new)
    m['mv'] = G.rep(m['mv'], [
        ('(the 1.11.0 count, the 1.11.0 writer in\n    its room,', "(A1's count, the 1.11.0 writer in\n    A1's room,", 1),
        ('`cares_versions_x86` on its MAIN side', '`cares_versions_a1_x86j` on its MAIN side', 1),
    ], 'mainV')
    mainE = ('/-\n  STATUS-vir row 771 stage 2b (PREDICTIONS-CARES-A1-X86J-3): `cares_versions_a1_x86j_closedV` on its MAIN side, all four\n'
             '  conjuncts, as row 739 V3 did for 1.11.0. A DELTA on X86MainEj (imported): the one new walk is the 1.11.0 writer\'s in A1\'s\n'
             '  room (`okWA1j`, kernel `decide`, X86MainEj\'s text under renames); A1\'s count is X86MainKA1j\'s `okKA1j`, the size\'s\n'
             '  X86MainZj\'s `okZj`, the 1.12.0 writer\'s X86MainEj\'s `okEj`. The `#eval` measures the writer\'s stop index in A1\'s room.\n'
             '  GENERATED by tools/mk_cares_a1_x86j_s5.py. Never retyped.\n-/\n'
             'import Brownfield.S2B.X86WitEA1j\nimport Brownfield.S2B.X86MainEj\nimport Brownfield.S2B.X86MainKA1j\n'
             'import Brownfield.S2B.WRunOk\n\n'
             'namespace Brownfield.S2BXJ\nopen Brownfield.S2BX\n'
             'open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD\nopen Brownfield.CRA1 (cntA1)\n\n'
             '/-- The 1.11.0 writer\'s start state in A1\'s room, as `cares_versions_a1_x86j_closedV`\'s statement names it (conjunct 1\'s\n'
             '    is X86MainKA1j\'s s0KA1j). -/\n'
             + m['s0'] + '\nset_option maxRecDepth 200000 in\n' + m['ok'] + '\n' + m['mv'].rstrip('\n') + '\n\n' + m['ev']
             + '\nend Brownfield.S2BXJ\n\n#check @Brownfield.S2BXJ.cares_versions_a1_x86j_mainV\n'
             '#print axioms Brownfield.S2BXJ.okWA1j\n#print axioms Brownfield.S2BXJ.cares_versions_a1_x86j_mainV\n')
    HK = ('/-\n  STATUS-vir row 771 stage 2b (PREDICTIONS-CARES-A1-X86J-3): a CLOSED witness of the HARDENED agent-written fix A1\'s\n'
          '  `cares_count_a1_x86j_value` at the name "a" (cntA1 = 3 there), GENERATED by tools/mk_cares_a1_x86j_s5.py from X86WitKj.lean\n'
          '  (row 735 4b) under stage 1\'s token rules. Reused (imported): X86WitZv\'s store σZ, layZ, cpuZ, driverCall_z, hliveZ and the\n'
          '  source facts; X86WitZj\'s `hbyteZ`. New: the code facts and the source run for `eTyKA1j`, and `hKA1Zk`. Never retyped.\n-/\n')
    HM = ('/-\n  STATUS-vir row 771 stage 2b (PREDICTIONS-CARES-A1-X86J-3): the HARDENED agent-written fix A1\'s count on its MAIN side at\n'
          '  the name "a": the word run of its table from G\'s start state stops, and no state on the way has a reason to return RES at\n'
          '  `layZ` (WRunOk\'s linear walk, kernel `decide`; fuel 1000 is a bound, not the stop index), so `left_of_noRes` drops the\n'
          '  resource disjunct of `cares_count_a1_x86j_closedK`. GENERATED by tools/mk_cares_a1_x86j_s5.py from X86MainKj.lean (row\n'
          '  735 4c); the HARDENED 1.11.0 count\'s stop index is printed beside A1\'s. Never retyped.\n-/\n')
    objs = {'X86WitKA1j': HK + out['WitK'], 'X86MainKA1j': HM + out['MainK'], 'X86WitEA1j': witE, 'X86MainEA1j': mainE}
    allowed = {'Brownfield.S2B.TypedKj', "TypedKj's", 'X86MainKj', 'eTyKj', 'Γkj', 'X86WitKj.lean', 'X86MainKj.lean'}
    for k, t in objs.items():
        left = sorted({x for x in TOK.findall(t) if ('Kj' in x or 'kj' in x) and 'KA1j' not in x and 'ka1j' not in x} - allowed)
        if left:
            die('%s keeps %s' % (k, left))
        for bad in ('cntK', 'hKZk', 'hoff', 'cares_count_x86j', 'TypedKv'):
            if re.search(r"(?<![%s])%s" % (G.IDC, re.escape(bad)), t):
                die('%s keeps %r' % (k, bad))
    if objs['X86MainKA1j'].count('eTyKj') != 3:
        die('X86MainKA1j: the comparison names eTyKj %d times' % objs['X86MainKA1j'].count('eTyKj'))
    muts = {
        'X86WitKA1jMutB': G.rep(objs['X86WitKA1j'], [('theorem hKA1Zk : cntA1 p0Z fnZ 1 < 2 ^ 31 := by decide\n',
                                                     'theorem hKA1Zk : cntA1 p0Z fnZ 1 < 3 := by decide\n', 1)], 'R1'),
        'X86MainKA1jMutF': G.rep(objs['X86MainKA1j'], [('.2 1000 s0KA1j = true', '.2 100 s0KA1j = true', 1)], 'R2'),
        'X86MainEA1jMutF': G.rep(objs['X86MainEA1j'], [('.2 2000 s0WA1j = true', '.2 647 s0WA1j = true', 1)], 'R3'),
    }
    for name, decl, tok in (('X86WitKA1jMutB', 'hKA1Zk', 'hKA1Zk'), ('X86MainKA1jMutF', 'okKA1j', None),
                            ('X86MainEA1jMutF', 'okWA1j', None)):
        ss = sites(muts[name], decl, tok)
        print('%s: %d predicted error site(s): %s' % (name, len(ss), ', '.join(':%d:%d' % s for s in ss)))
    for k, t in list(objs.items()) + list(muts.items()):
        print('   %s: %d lines, %d B' % (k, t.count('\n'), len(t.encode('utf-8'))))
    if '--dry-run' in argv:
        d = argv[argv.index('--dry-run') + 1]
        writes = [(os.path.join(d, k + '.lean'), t) for k, t in list(objs.items()) + list(muts.items())]
    elif '--objects' in argv:
        writes = [(os.path.join(S, k + '.lean'), t) for k, t in objs.items()]
    else:
        writes = [(os.path.join('attempts', k + '.lean'), t) for k, t in muts.items()]
    for path, t in writes:
        with open(path, 'x', encoding='utf-8') as f:
            f.write(t)
        print('mk_cares_a1_x86j_s5: wrote %s' % path)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
