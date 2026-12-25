#!/usr/bin/env python3
"""cjson_x86_price.py: row 1051 (PREDICTIONS-PRICE-CJSON-X86): what cJSON_Minify's x86 half can take from its L2 half, measured. No Lean is run.

usage: python3 -I -B tools/cjson_x86_price.py [--selftest]     (any cwd)

1 STILL CYCLES. The jumps of the term (back_edges.py's reading of T's own output, refused unless T regenerates the registered file) as a graph on the block numbers. An edge MOVES when the jump writes one of the two index
  slots (x.1 into, x.2 json). A STILL cycle is a cycle with no moving edge: a proof that forgets the cells between two blocks has no measure that goes down on it. For each strongly connected part of the still edges the blocks are printed,
  and which single blocks, taken out, leave no still cycle at all.
2 WHAT L2'S PROOFS ARE MADE OF. Each declaration of GreenCjJ, J2, J3, J4 is a BLOCK proof (it unfolds TC or runs a block: `goC`, `goRC`), a RULE (its statement or proof names Triple), or neither: a proof that only puts
  other lemmas together. Of the last kind, those that name TC, or a definition or a lemma that does, are CARRIED: a copy over another predicate needs their text again and no new proof; the others are FREE of it. For the block
  proofs, the tactic heads and the rules that they name, with their counts.
LIMITS: text, not terms: a declaration is read from its first word to the next blank line at column 0; "neither" says that Triple and TC's body are not NAMED in it. A still cycle is a cycle of the graph, not of a run.
--selftest: P1 a planted moving edge breaks the cycle; P2 a planted still self-loop is found; P3 a declaration with `unfold TC` planted in its proof changes class; P4 a lemma that names a lemma
that names TC is carried, and one that names neither is free.
"""
import importlib.util
import os
import re
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
_s = importlib.util.spec_from_file_location('back_edges', os.path.join(HERE, 'back_edges.py'))
BE = importlib.util.module_from_spec(_s)
_s.loader.exec_module(BE)
INDEX = {1, 2}
FILES = ['GreenCjJ', 'GreenCjJ2', 'GreenCjJ3', 'GreenCjJ4']


def graph(es):
    """{(s, k): True when EVERY such jump moves an index}"""
    g = {}
    for s, k, rest in es:
        mv = any(i in INDEX for i, _ in BE.changed(rest))
        g[(s, k)] = g.get((s, k), True) and mv
    return g


def sccs(nodes, adj):
    """strongly connected parts that hold a cycle (Tarjan, iterative enough for 49 nodes)"""
    idx, low, st, on, out, n = {}, {}, [], set(), [], [0]

    def go(v):
        idx[v] = low[v] = n[0]
        n[0] += 1
        st.append(v)
        on.add(v)
        for w in adj.get(v, ()):
            if w not in idx:
                go(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            c = []
            while True:
                w = st.pop()
                on.discard(w)
                c.append(w)
                if w == v:
                    break
            if len(c) > 1 or v in adj.get(v, ()):
                out.append(sorted(c))
    for v in nodes:
        if v not in idx:
            go(v)
    return sorted(out)


def still(g, drop=()):
    adj = {}
    for (s, k), mv in g.items():
        if not mv and s not in drop and k not in drop:
            adj.setdefault(s, []).append(k)
    nodes = sorted({x for e in g for x in e if x not in drop})
    return sccs(nodes, adj)


def decls(t):
    """(name, text) of each theorem, def and example"""
    t = re.sub(r'/-.*?-/', '', t, flags=re.S)
    parts = re.split(r'^(?=(?:theorem|def|example|macro|syntax|macro_rules|totalise)\b)', t, flags=re.M)
    out = []
    for p in parts[1:]:
        p = re.split(r'\n\n(?=\S)', p)[0]
        m = re.match(r'(theorem|def|example)\s+([^\s:({]+)?', p)
        if m and m.group(1) != 'example':
            out.append((m.group(2), p))
    return out


def kind(p):
    if re.search(r'\bunfold TC\b|\bgoC \d|\bgoRC ', p):
        return 'block'
    if re.search(r'(?<![A-Za-z₂])Triple(?![A-Za-z])|TripleH', p):
        return 'rule'
    return 'neither'


def carried(ds):
    """the names of ds that name TC, at any depth within ds"""
    word = {nm: set(re.findall(r"[A-Za-z_][\w']*", p)) - {nm} for nm, p in ds}
    got = {nm for nm in word if 'TC' in word[nm]} | {'TC'}
    while True:
        new = {nm for nm in word if word[nm] & got} - got
        if not new:
            return got - {'TC'}
        got |= new


def heads(p):
    """the rules and tactics that a block proof names, from its `:= by` on"""
    b = p[p.index(':= by') + 5:] if ':= by' in p else p
    return re.findall(r'(?<![\w.])(goC|goRC|jC|vrunC|vrunVJ|vrunV|ite_cases|ret_rule\'|st1|ld1|unfold|vomega|omega|simp|rw|cases|subst|obtain|have|absurd|not_dec_true|dec_false|of_decide_eq_true|of_decide_eq_false|of_b8_zero|toNat8)(?![\w₂])', b)


def selftest():
    es = [(3, 15, ('int', 0)), (15, 3, ('int', 0))]
    g = graph(es)
    p1 = still(g) == [[3, 15]] and still({(3, 15): False, (15, 3): True}) == []
    p2 = still({(4, 4): False}) == [[4]]
    a = 'theorem x (h : TC p) : TC q := by\n  exact h\n'
    p3 = kind(decls(a)[0][1]) == 'neither' and kind(decls(a.replace('exact h', 'unfold TC; exact h'))[0][1]) == 'block'
    p4 = carried([('a', 'def a := TC 1'), ('b', 'theorem b := a'), ('c', 'theorem c := d'), ('d', 'theorem d := 1')]) == {'a', 'b'}
    print('selftest: P1 %s P2 %s P3 %s P4 %s' % (p1, p2, p3, p4))
    return 0 if p1 and p2 and p3 and p4 else 1


def main(argv):
    if argv[1:] == ['--selftest']:
        return selftest()
    if argv[1:]:
        print('REFUSED: no argument but --selftest')
        return 5
    blocks, (_, _, tl, n, sha) = BE.term('cjson_j')
    lab = {t: l for t, l, _ in blocks}
    g = graph(BE.edges(blocks))
    print('1. the term: %s, %d B, sha256/12=%s; %d blocks, %d edges, %d of them always move an index' % (tl, n, sha, len(blocks), len(g), sum(g.values())))
    parts = still(g)
    print('   still cycles: %d strongly connected part(s)' % len(parts))
    for c in parts:
        print('     %d blocks: %s' % (len(c), ' '.join('b%d' % x for x in c)))
    cut = [x for x in sorted({y for c in parts for y in c}) if not still(g, (x,))]
    print('   blocks on EVERY still cycle: %s' % ', '.join('b%d %s' % (x, lab[x]) for x in cut))
    print('2. the L2 proofs')
    tot, H, every = {}, {}, []
    for f in FILES:
        ds = decls(open(os.path.join(ROOT, 'Brownfield', f + '.lean'), encoding='utf-8').read())
        every += ds
        by = {}
        for nm, p in ds:
            by.setdefault(kind(p), []).append((nm, p.count('\n') + 1))
        for k, v in by.items():
            a, b = tot.get(k, (0, 0))
            tot[k] = (a + len(v), b + sum(x for _, x in v))
            if k == 'block':
                for nm, p in ds:
                    if kind(p) == 'block':
                        for h in heads(p):
                            H[h] = H.get(h, 0) + 1
        print('   %-10s %3d declarations: %s' % (f, len(ds), '; '.join('%s %d (%d lines)' % (k, len(v), sum(x for _, x in v)) for k, v in sorted(by.items()))))
        print('              rules: %s' % ' '.join(nm for nm, _ in by.get('rule', [])))
    print('   in all: %s' % '; '.join('%s %d (%d lines)' % (k, a, b) for k, (a, b) in sorted(tot.items())))
    car = carried(every)
    ne = [(nm, p.count('\n') + 1) for nm, p in every if kind(p) == 'neither']
    a, b = [x for x in ne if x[0] in car], [x for x in ne if x[0] not in car]
    print('   of the %d that are neither: carried %d (%d lines), free %d (%d lines)' % (len(ne), len(a), sum(x for _, x in a), len(b), sum(x for _, x in b)))
    print('     carried: %s' % ' '.join(nm for nm, _ in a))
    print('   the block proofs name: %s' % ', '.join('%s %d' % x for x in sorted(H.items(), key=lambda x: -x[1])))
    print('LIMITS: text and a graph, no Lean; a still cycle is a cycle of the graph, not of a run.')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
