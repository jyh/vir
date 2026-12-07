#!/usr/bin/env python3
"""cares_whole_x86_census.py — STATUS-vir row 798 (a), no Lean: what the whole of c-ares ares_create_query's hardened term
(cut_planner.EXTRA's `cares_whole_j`) carries that NO term already through the hardened x86 chain carries.

THE POPULATION is derived, never typed: cut_planner.EXTRA's row-790 entries (every hardened program proved through stage 3,
each with a committed TL file), each rebuilt by T and refused unless it regenerates its TL file byte for byte (CP1).
For every term it walks T's named AST (llvm2s1.py's Code/Opd) and counts a VOCABULARY of features:
  code:<kind>          ret · letE · app · ite · letOp:<op> (a `.m` op by its constructor's head word)
  opd:<kind>           var · int · bool · cap · lean · bits:w<N> · prim:<name>/<arity> · code:fix|lam · pair · fst · snd
  letE<-<kind>         the bound code's head under a letE (letE<-ite:<arm0 head>/<arm1 head> for an ite)
  gamma0:<n>           Γ₀'s cap count (info['capvar'])
  info:<key>           each T info key present (heapcap, outtag, gepchain, movechk, …)
and prints, per feature, the subject's count beside the population's maximum and the number of terms carrying it. A feature in
NO population term is NEW; a count above every population term's is MORE.
LIMITS (printed with the verdict): a vocabulary census is SYNTAX. A feature every population term carries can still be new to
the checker in COMBINATION (e.g. a store into a fourth cap); the typing, statics and stage-3 verdicts are Lean's and are not
read here. The opd/code kinds are T's AST, one level above Lean's (`.m` ops are folded by their head word).
usage: python3 -I tools/cares_whole_x86_census.py [--selftest]   (any cwd)"""
import collections
import contextlib
import importlib.util
import io
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SUBJECT = 'cares_whole_j'


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    with contextlib.redirect_stdout(io.StringIO()):
        spec.loader.exec_module(m)
    return m


CP = load('cut_planner')


def op_name(op):
    if isinstance(op, tuple):   # ('m', ('ofInt', w)) and the like: the `.m` constructor's head word
        inner = op[1]
        return 'm.' + (inner[0] if isinstance(inner, tuple) else str(inner))
    return str(op)


def head(c):
    if c[0] == 'letOp':
        return 'letOp:' + op_name(c[1])
    return c[0]


def walk_opd(o, cnt):
    t = o[0]
    if t == 'bits':
        cnt['opd:bits:w%d' % o[1]] += 1
    elif t == 'prim':
        cnt['opd:prim:%s/%d' % (o[1], len(o[2]))] += 1
        for a in o[2]:
            walk_opd(a, cnt)
    elif t == 'code':
        cnt['opd:code:%s' % ('fix' if o[1] else 'lam')] += 1
        walk_code(o[3], cnt)
    elif t == 'pair':
        cnt['opd:pair'] += 1
        walk_opd(o[1], cnt)
        walk_opd(o[2], cnt)
    elif t in ('fst', 'snd'):
        cnt['opd:' + t] += 1
        walk_opd(o[1], cnt)
    elif t in ('var', 'int', 'bool', 'cap', 'lean'):
        cnt['opd:' + t] += 1
    else:
        raise SystemExit('REFUSED: an operand kind the census does not know: %r' % (t,))


def walk_code(c, cnt):
    t = c[0]
    if t == 'ret':
        cnt['code:ret'] += 1
        walk_opd(c[1], cnt)
    elif t == 'letE':
        cnt['code:letE'] += 1
        b = c[1]
        if b[0] == 'ite':
            cnt['letE<-ite:%s/%s' % (head(b[2]), head(b[3]))] += 1
        else:
            cnt['letE<-' + head(b)] += 1
        walk_code(c[1], cnt)
        walk_code(c[3], cnt)
    elif t == 'letOp':
        cnt['code:letOp:' + op_name(c[1])] += 1
        for a in c[2]:
            walk_opd(a, cnt)
        walk_code(c[4], cnt)
    elif t == 'app':
        cnt['code:app'] += 1
        walk_opd(c[1], cnt)
        walk_opd(c[2], cnt)
    elif t == 'ite':
        cnt['code:ite'] += 1
        walk_opd(c[1], cnt)
        walk_code(c[2], cnt)
        walk_code(c[3], cnt)
    else:
        raise SystemExit('REFUSED: a code kind the census does not know: %r' % (t,))


def vocab(prog, info):
    cnt = collections.Counter()
    walk_code(prog, cnt)
    cnt['gamma0:%d' % len(info.get('capvar', []))] += 1
    for k in sorted(info):
        if k not in ('fname', 'params', 'layout', 'slots', 'arrays', 'ptr_slots', 'undef_passed', 'labels', 'layer', 'capvar'):
            cnt['info:' + k] += 1
    return cnt


def population():
    """(name, ll, flags, tl) for the row-790 entries of cut_planner.EXTRA, selected by that list's CONSTRUCTION: each is
    `(tl[3:], …, 'Brownfield/%s.lean' % tl)`, so its name is its TL file's stem without `TL_`. Row 848: the old selection
    ("every entry but the two cares_whole terms") silently took in each entry registered later for PRICING (row 827's W twin,
    row 839's two musl terms), so a re-run read 16 terms where this census was written over 13 (X5)."""
    rows = [r for r in CP.EXTRA if r[0] == os.path.basename(r[3])[3:-len('.lean')]]
    if not rows:
        raise SystemExit('REFUSED: cut_planner.EXTRA holds no row-790 entry')
    return rows


def build(row):
    name, ll, flags, tl = row
    prog, info, ok, size, sha, _ = CP.build(name, ll, flags, tl)
    if not ok:
        raise SystemExit('REFUSED (CP1): %s does not regenerate %s byte for byte' % (name, tl))
    return prog, info, size, sha


def compare(subj, pop):
    """pop: {name: Counter}. Returns rows (feature, subject count, population max, carriers, verdict)."""
    rows = []
    for f in sorted(set(subj) | set().union(*pop.values())):
        s = subj.get(f, 0)
        carriers = sum(1 for c in pop.values() if c.get(f, 0) > 0)
        mx = max(c.get(f, 0) for c in pop.values())
        if s and not carriers:
            v = 'NEW'
        elif s > mx and not f.startswith('gamma0:'):
            v = 'MORE'
        else:
            v = ''
        rows.append((f, s, mx, carriers, v))
    return rows


def report(subject_row, pop_rows, out=print):
    sprog, sinfo, ssize, ssha = build(subject_row)
    subj = vocab(sprog, sinfo)
    pop, sizes = {}, {}
    for r in pop_rows:
        prog, info, size, sha = build(r)
        pop[r[0]] = vocab(prog, info)
        sizes[r[0]] = (size, sha, len(info['labels']), len(info.get('capvar', [])))
    out('POPULATION (cut_planner.EXTRA row-790 entries, each CP1 byte-identical to its TL file): %d terms' % len(pop))
    for n in sorted(sizes):
        size, sha, nb, ng = sizes[n]
        out('  %-28s TL %8d B  sha256/12 %s  blocks %3d  Γ₀ caps %d' % (n, size, sha, nb, ng))
    out('SUBJECT %s: TL %d B  sha256/12 %s  blocks %d  Γ₀ caps %d  (Γ₀ = %s)' % (
        subject_row[0], ssize, ssha, len(sinfo['labels']), len(sinfo.get('capvar', [])), sinfo.get('capvar')))
    big = max(sizes.items(), key=lambda kv: kv[1][0])
    out('SIZE: the subject TL is %.2fx the largest population TL (%s, %d B)' % (ssize / big[1][0], big[0], big[1][0]))
    rows = compare(subj, pop)
    out('%-34s %8s %8s %9s  %s' % ('feature', 'subject', 'pop max', 'carriers', 'verdict'))
    for f, s, mx, c, v in rows:
        if s or v:
            out('%-34s %8d %8d %6d/%-2d  %s' % (f, s, mx, c, len(pop), v))
    new = [r for r in rows if r[4] == 'NEW']
    more = [r for r in rows if r[4] == 'MORE']
    out('VERDICT: %d NEW feature(s) %s; %d MORE feature(s) %s' % (
        len(new), [r[0] for r in new], len(more), [r[0] for r in more]))
    out('LIMITS: syntax only. A feature the population carries can be new to the checker in combination (a fourth cap); '
        'the typing, statics and stage-3 verdicts are Lean\'s and are not read here; `.m` ops are folded by head word.')
    return new, more


def selftest():
    fails = []
    pop_rows = population()
    base = {r[0]: r for r in CP.EXTRA}
    subj_row = base[SUBJECT]
    # X1 (positive control): a planted prim no term has, inside the subject, reads NEW and is named.
    sprog, sinfo, _, _ = build(subj_row)
    planted = ('letOp', 'store', [('prim', 'zzplant', [('int', 0)])], 'pl', sprog)
    pop = {r[0]: vocab(*build(r)[:2]) for r in pop_rows}
    rows = compare(vocab(planted, sinfo), pop)
    newp = [r[0] for r in rows if r[4] == 'NEW']
    if 'opd:prim:zzplant/1' not in newp:
        fails.append('X1: a planted prim was not read NEW (%s)' % newp)
    # X2 (negative control): a population member as the subject reads 0 NEW. The member is one that carries a feature NO other
    # term carries, so a comparison that drops the member's own count (a carriers off-by-one) reads that feature NEW here.
    uniq = {n: [f for f in c if sum(1 for d in pop.values() if d.get(f, 0) > 0) == 1] for n, c in pop.items()}
    member = sorted((n for n in uniq if uniq[n]), key=lambda n: (-len(uniq[n]), n))
    if not member:
        fails.append('X2: no population term carries a unique feature, so this control cannot reach its axis')
    elif any(r[4] == 'NEW' for r in compare(pop[member[0]], pop)):
        fails.append('X2: %s read NEW against its own population' % member[0])
    # X3 (refusal): the hardened subject against the PLAIN term's TL file is refused by CP1.
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            build((SUBJECT, subj_row[1], subj_row[2], base['cares_whole'][3]))
        fails.append('X3: a TL mismatch was not refused')
    except SystemExit as e:
        if 'CP1' not in str(e):
            fails.append('X3: refused for another reason: %s' % e)
    # X4 (count axis): one extra store in the subject moves code:letOp:store by exactly 1.
    a = vocab(sprog, sinfo)['code:letOp:store']
    b = vocab(('letOp', 'store', [('var', 'v'), ('int', 0), ('int', 0)], 's', sprog), sinfo)['code:letOp:store']
    if b != a + 1:
        fails.append('X4: one planted store moved the count by %d' % (b - a))
    # X5 (population axis, row 848): EXTRA grows after row 790 (rows 827 and 839 registered W's and musl's terms for PRICING,
    # none of them in this population). A planted later entry must stay out of population(), and every live member must be a
    # row-790 entry by that list's construction (its name is its TL file's stem without `TL_`).
    saved = list(CP.EXTRA)
    try:
        CP.EXTRA.append(('zz_planted_j', subj_row[1], dict(subj_row[2]), 'Brownfield/TL_zz_planted_mcvj.lean'))
        if 'zz_planted_j' in [r[0] for r in population()]:
            fails.append('X5: a planted later EXTRA entry entered the population')
    except SystemExit as e:
        fails.append('X5: population() refused with a planted later entry: %s' % e)
    finally:
        CP.EXTRA[:] = saved
    off = [r[0] for r in population() if r[0] != os.path.basename(r[3])[3:-len('.lean')]]
    if off:
        fails.append('X5: population() holds %d entries that are not row-790 entries: %s' % (len(off), off))
    for f in fails:
        print('SELFTEST FAIL', f)
    red = {f.split(':')[0] for f in fails}   # an arm may print more than one FAIL line (X5's two clauses)
    print('SELFTEST %s: %d of 5 arms' % ('PASS' if not fails else 'FAIL', 5 - len(red)))
    return 0 if not fails else 1


def main(argv):
    if '--selftest' in argv:
        return selftest()
    base = {r[0]: r for r in CP.EXTRA}
    report(base[SUBJECT], population())
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
