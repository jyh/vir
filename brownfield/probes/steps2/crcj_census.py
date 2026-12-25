#!/usr/bin/env python3
"""STATUS-vir row 1026: adlerj_census.py (row 1025) with three changes made by a script (mk_crcj_census.py, in the seat's kit of
row 1026): C1 only when a first printer's log is given; the real labels, not 0..30; this paragraph. Row 1025's text follows.
A census of probes/steps2/AdlerJPaths.lean's log,
read from the log, nothing typed. That printer (CaresPaths.lean's, the fourth version: tests carry `@s`, loads and let-blocks are
printed, a load at a negative constant index ends its path as FAULT, an unfollowed value is named `<...>`) prints two reports,
headed `TERM plain` and `TERM hardened`: adler32_z's plain `--cap-var` term and its `--poison-join` term.
  `parse_new(report)` reads one report into adler_claims.py's structure (row 996: kind, price, tests, words, to), normalised to the
  first printer's text: `@s` dropped from tests; loads, stores and the let-block brackets dropped from the path (counted apart); every
  `<...>` replaced by `?`; a word that is `?` left out (the first printer printed nothing for it). A FAULT path has kind 'fault'.
Prints:
  C1 (a control on the printer): the plain report, so normalised, against the first printer's log of the same term (bf-1219, read
     by adler_claims.py's own `parse`): label by label, the same paths in the same order, kinds, targets, prices, tests and words.
  For each term: paths by kind, let-blocks, FAULT leaves, loads; then, label by label, the hardened paths against the plain ones:
     the calls and returns matched in order (same kind and target), the price difference of each, and the FAULT leaves' prices.
  The back edges of both terms with their prices.
Usage (from brownfield/): python3 -B probes/steps2/crcj_census.py logs/bf-1307.log   (crc32_z: no first printer's log)"""
import importlib.util, os, re, sys
from collections import Counter


def load_adler_claims():
    here = os.path.dirname(os.path.abspath(__file__))
    spec = importlib.util.spec_from_file_location('adler_claims', os.path.join(here, 'adler_claims.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def split_reports(text):
    """the two reports, by their TERM lines; each ends at the next TERM line or at `saltbuild COUNTS`"""
    out = {}
    marks = [(m.start(), m.group(1)) for m in re.finditer(r'^TERM (\w+)\n', text, flags=re.M)]
    end = text.index('\nsaltbuild COUNTS')
    for i, (pos, name) in enumerate(marks):
        stop = marks[i + 1][0] if i + 1 < len(marks) else end
        out[name] = text[pos:stop].split('\n', 1)[1]
    return out


def unopq(s):
    """every `<...>` (an unfollowed value, possibly nested) replaced by `?`; `<s ` and `<=s ` are operators, not brackets"""
    out, i, n = [], 0, len(s)
    while i < n:
        if s[i] == '<' and not (s.startswith('<s ', i) or s.startswith('<=s ', i)):
            depth, j = 0, i
            while j < n:
                if s[j] == '<' and not (s.startswith('<s ', j) or s.startswith('<=s ', j)):
                    depth += 1
                elif s[j] == '>':
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            if depth != 0:
                raise ValueError(f'unbalanced <...> in {s!r}')
            out.append('?'); i = j + 1
        else:
            out.append(s[i]); i += 1
    return ''.join(out)


PATHLINE = re.compile(r'^  (?:NON-TAIL \(depth \d+\) )?(CALL f=(\S+) to (\S+)|RET|FAULT) price (\d+) \| ?(.*)$')


def norm_items(trail):
    """(tests, loads, stores, lets): tests normalised to the first printer's text"""
    tests, loads, stores, lets = [], 0, 0, 0
    for it in (trail.split(' ; ') if trail.strip() else []):
        it = it.strip()
        if it.startswith('{LOAD '):
            loads += 1; continue
        if it.startswith('{STORE '):
            stores += 1; continue
        if it.startswith('LET{@'):
            lets += 1; continue
        if re.fullmatch(r'\}@\d+', it):
            continue
        m = re.fullmatch(r'(.*)@(\d+)', it)
        if not m:
            raise ValueError(f'a path item without its price: {it!r}')
        tests.append(unopq(m.group(1)))
    return tests, loads, stores, lets


def parse_new(report):
    """one report -> (main, labels) in adler_claims.parse's structure, plus per-path counts (loads, stores, lets)"""
    lines = report.splitlines()
    main, labels, cur, i = None, {}, None, 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('table length'):
            m = re.search(r'MAIN: price (\d+) f=(\S+) words\((\d+)\) (.*)$', ln)
            main = (int(m.group(1)), m.group(2), int(m.group(3)), m.group(4))
        elif ln.startswith('LABEL '):
            cur = int(ln.split()[1]); labels[cur] = []
        elif PATHLINE.match(ln):
            m = PATHLINE.match(ln)
            tests, loads, stores, lets = norm_items(m.group(5))
            p = dict(price=int(m.group(4)), tests=tests, loads=loads, stores=stores, lets=lets,
                     nontail=ln.startswith('  NON-TAIL'))
            if m.group(1) == 'RET':
                p.update(kind='ret', words={})
            elif m.group(1) == 'FAULT':
                p.update(kind='fault', words={})
            else:
                w = re.match(r'\s+words\((\d+)\) ?(.*)$', lines[i + 1]); i += 1
                words = {}
                for item in unopq(w.group(2)).split():
                    j, v = item.split(':', 1)
                    if v != '?':
                        words[int(j)] = v
                p.update(kind='call', f=m.group(2), to=int(m.group(3)), words=words, n=int(w.group(1)))
            labels[cur].append(p)
        elif ln.strip().startswith(('REFUSED', 'DEAD')):
            labels[cur].append(dict(kind='refused', text=ln.strip()))
        elif ln.strip():
            raise ValueError(f'an unread line: {ln!r}')
        i += 1
    return main, labels


KEYS = ('kind', 'to', 'price', 'tests', 'words')


def strip(p):
    return {k: p.get(k) for k in KEYS}


def main():
    text = open(sys.argv[1], encoding='utf-8').read()
    reps = split_reports(text)
    print(f'reports: {list(reps)}')
    terms = {name: parse_new(r) for name, r in reps.items()}
    pmain, plabels = terms['plain']
    if len(sys.argv) < 3:
        print('C1 not run: no first printer\'s log given')
        olabels = None
    else:
        ac = load_adler_claims()
        omain, olabels = ac.parse(sys.argv[2])
    # C1: the plain report against the first printer's
    bad = []
    if olabels is None:
        pass
    elif omain != pmain:
        bad.append(f'MAIN {omain} vs {pmain}')
    if olabels is not None and sorted(olabels) != sorted(plabels):
        bad.append(f'labels {sorted(olabels)} vs {sorted(plabels)}')
    npaths = 0
    for k in sorted(olabels or {}):
        a, b = [strip(p) for p in olabels[k]], [strip(p) for p in plabels.get(k, [])]
        npaths += len(a)
        if a != b:
            bad.append(f'label {k}: {a} vs {b}')
    if olabels is not None:
        print(f'C1 plain report (this printer, normalised) vs {sys.argv[2]} (the first printer): {len(olabels)} labels, {npaths} paths: '
              + ('EQUAL' if not bad else f'{len(bad)} DIFFERENCES'))
    for d in bad[:10]:
        print('   ', d[:400])
    # the real labels: drop the default arm's repeats (a trailing run equal to the last label)
    REAL = {}
    for name, (mn, labels) in terms.items():
        last = max(labels)
        k = last
        while k - 1 in labels and labels[k - 1] == labels[last]:
            k -= 1
        ps = [p for l in labels if l <= k for p in labels[l]]
        REAL[name] = k
        cr = [p for p in ps if p['kind'] != 'fault']
        print(f'{name}: MAIN price {mn[0]}; labels 0..{k} real ({last - k} default-arm repeats dropped); paths {len(ps)}: '
              f'{dict(Counter(p["kind"] for p in ps))}; on the call and return paths: let-blocks {sum(p.get("lets", 0) for p in cr)}, '
              f'loads {sum(p.get("loads", 0) for p in cr)}, stores {sum(p.get("stores", 0) for p in cr)}; '
              f'non-tail calls {sum(1 for p in ps if p.get("nontail"))}')
    hmain, hlabels = terms['hardened']
    print(f'MAIN: plain {pmain[0]} hardened {hmain[0]}; words equal: {pmain[3] == hmain[3]}')
    # label by label
    tot = Counter()
    for k in sorted(plabels):
        P = [p for p in plabels[k] if p['kind'] != 'fault']
        H = [p for p in hlabels[k] if p['kind'] != 'fault']
        F = [p for p in hlabels[k] if p['kind'] == 'fault']
        same_shape = [(p['kind'], p.get('to')) for p in P] == [(p['kind'], p.get('to')) for p in H]
        if not same_shape:
            print(f'  label {k}: SHAPES DIFFER: plain {[(p["kind"], p.get("to")) for p in P]} hardened {[(p["kind"], p.get("to")) for p in H]}')
            tot['shape differs'] += 1
            continue
        diffs = [h['price'] - p['price'] for p, h in zip(P, H)]
        wsame = all(p['words'] == h['words'] for p, h in zip(P, H))
        # the tests but the byte tests (an unfollowed test value, `?` or `NOT ?` once normalised), which only the hardened term has
        tsame = all([t for t in p['tests'] if t not in ('?', 'NOT ?')] == [t for t in h['tests'] if t not in ('?', 'NOT ?')]
                    for p, h in zip(P, H))
        nbyte = sum(t in ('?', 'NOT ?') for h in H for t in h['tests']) - sum(t in ('?', 'NOT ?') for p in P for t in p['tests'])
        lets = sum(h['lets'] for h in H)
        loads_p, loads_h = sum(p['loads'] for p in P), sum(h['loads'] for h in H)
        tot['labels'] += 1
        tot['tests differ'] += not tsame
        if any(diffs) or F or not wsame or not tsame:
            print(f'  label {k}: paths {len(P)} (+{len(F)} FAULT); price +{sorted(set(diffs))}; loads {loads_p} -> {loads_h}; '
                  f'let-blocks on its paths {lets}; words equal {wsame}; other tests equal {tsame}, byte tests added {nbyte}; '
                  f'FAULT prices {[f["price"] for f in F]}'
                  + (f'; plain prices {[p["price"] for p in P]}' if len(set(p['price'] for p in P)) > 1 else f'; plain price {P[0]["price"] if P else "-"}'))
        else:
            tot['unchanged'] += 1
    print(f'labels compared {tot["labels"]}, unchanged {tot["unchanged"]}, shapes differ {tot["shape differs"]}, '
          f'other tests differ {tot["tests differ"]}')
    for name, (mn, labels) in (('plain', terms['plain']), ('hardened', terms['hardened'])):
        be = [(k, p['to'], p['price'], p['words'].get(5), p['words'].get(7)) for k in sorted(labels) if k <= REAL[name]
              for p in labels[k] if p['kind'] == 'call' and p['to'] <= k]
        print(f'{name} back edges (from, to, price, word 5, word 7): {be}')
    # elementary cycles of the call graph (labels 0..30), each with its price (the largest path on each edge) and its change of word 5
    # (`w5-c` is -c, `w5` is 0, anything else is not followed: None)
    def d5(w):
        v = w.get(5, 'w5')
        m = re.fullmatch(r'w5(?:([+-])(\d+))?', v)
        return None if not m else (0 if not m.group(1) else (int(m.group(2)) if m.group(1) == '+' else -int(m.group(2))))
    for name, (mn, labels) in (('plain', terms['plain']), ('hardened', terms['hardened'])):
        edges = {}
        for k in labels:
            if k > REAL[name]:
                continue
            for p in labels[k]:
                if p['kind'] == 'call':
                    e = edges.setdefault((k, p['to']), [0, d5(p['words'])])
                    e[0] = max(e[0], p['price'])
                    if e[1] != d5(p['words']):
                        e[1] = None
        succ = {}
        for (a, b) in edges:
            succ.setdefault(a, []).append(b)
        cyc = []
        def dfs(s, v, seen, path):
            for t in sorted(succ.get(v, ())):
                if t == s:
                    cyc.append(path + [t])
                elif t > s and t not in seen:
                    dfs(s, t, seen | {t}, path + [t])
        for s in sorted(succ):
            dfs(s, s, {s}, [s])
        out = []
        for c in cyc:
            es = [edges[(c[i], c[i + 1])] for i in range(len(c) - 1)]
            dw = None if any(e[1] is None for e in es) else sum(e[1] for e in es)
            out.append(f'{"->".join(map(str, c))} price {sum(e[0] for e in es)} word5 {dw}')
        print(f'{name} elementary cycles ({len(cyc)}): ' + ' · '.join(out))


if __name__ == '__main__':
    main()
