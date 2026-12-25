#!/usr/bin/env python3
"""STATUS-vir row 991 (PREDICTIONS-TOTAL-OF, addendum 1): every x86 theorem of the layer with "every run that returns" discharged.

For each Transfer file Brownfield/S2B/Transfer<Xx>.lean and each theorem `<xx>_value_typed…` of it this writes Brownfield/S2B/Total<Xx>.lean:
  * `totalise V`, V the L2 value theorem that the transfer proof applies (TotalOf.lean rewrites V's proof term; the kernel checks it);
  * `<xx>_typed_halts…`: the transfer theorem's own binders, byte for byte up to its run, and the conclusion that such a run exists;
  * `<T>_total` for each x86 theorem T of the program: T's statement byte for byte, with the premise of a returning run
    (`∀ a σ' w, Steps₂ (…) (.ret a, σ') → Atom.eval a = some w →`) replaced by `∃ σ',`;
  * `<xx>_roomy`, RoomTail.lean's Boolean on the program's code with the numbers of tools/rooms.tsv, and `<T>_reaches`, `<T>_total` with two
    premises more (room for those numbers) and without the alternative "or it stops out of room".
Nothing is typed by hand: names, binders and arguments are read from the files. An argument of the halting theorem that T has no
binder of the same name for is left to `assumption` and `omega`, or is taken from EXTRA.

usage: python3 -I tools/mk_total.py             write the files
       python3 -I tools/mk_total.py --dry DIR   write them into DIR
       python3 -I tools/mk_total.py --check     rc 0 iff the files in the tree are a fresh generation
       python3 -I tools/mk_total.py --list      program, transfer theorem, value theorem, x86 theorems
"""
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(HERE, 'Brownfield', 'S2B')
DONE = {'Cv'}            # crc32_z: X86CvTotal.lean, written by hand first
RUN = re.compile(r"∀ a σ' w, Steps₂ \((instL 0 .*?), σ ⊎ σf\) \(\.ret a, σ'\) → Atom\.eval a = some w →\s*")
# the arguments that a x86 theorem derives from its layout premise and does not state
EXTRA = {(xx, 'hLs'): '(by have := hpl s Ls hsR; omega)' for xx in ('Sv', 'Svj')}
# a value theorem that is the partial half of a total one (TripleH's `.1`): the total one is used as it is
ALREADY = {'dnM2_claim_x': 'DNV.M2.dnM2_claim',
           # cJSON (row 1053): GreenCjJ4.lean totalises its own claim, so the twin is there and no second `totalise` is written
           'CJV.cj_claim': 'CJV.cj_claim.tot'}


class Refused(Exception):
    pass


def theorems(text):
    """name -> (statement, proof), for each column-0 theorem; the statement is the text before the first `:= by` or ` :=` at its end."""
    out = {}
    for m in re.finditer(r'^theorem (\S+) ?(.*?)(?=^(?:theorem |/--|end |end$|set_option |#|def |section|namespace |example))', text, re.M | re.S):
        body = m.group(2)
        k = re.search(r' :=(?: by)?\s*\n', body)
        out[m.group(1)] = (body[:k.start()], body[k.end():]) if k else (body, '')
    return out


def binders(stmt):
    """[(open bracket, names, full text)] of the leading binder groups, and the rest after the colon."""
    i, out = 0, []
    while True:
        while stmt[i].isspace():
            i += 1
        c = stmt[i]
        if c == ':':
            return out, stmt[i + 1:].strip()
        if c not in '({[':
            raise Refused(f'binder expected, read {stmt[i:i + 40]!r}')
        d, j = 0, i
        while True:
            if stmt[j] in '({[':
                d += 1
            elif stmt[j] in ')}]':
                d -= 1
                if d == 0:
                    break
            j += 1
        g = stmt[i:j + 1]
        out.append((c, g[1:-1].split(' : ', 1)[0].split(), g))
        i = j + 1


def opens(text):
    return [l for l in text.split('\n') if l.startswith('open ')]


def read(p):
    return open(p, encoding='utf-8').read()


def programs():
    """Transfer stem -> list of (value_typed name, statement, link, frag, frag', V, args)."""
    out = {}
    for p in sorted(glob.glob(os.path.join(S2B, 'Transfer*.lean'))):
        xx, text = os.path.basename(p)[8:-5], read(p)
        rows = []
        for name, (stmt, proof) in theorems(text).items():
            if '(hs : Steps₂' not in stmt or 's1_converse' not in proof:
                continue
            refl = re.search(r's1_refines _ \((.*?)\) \(σ ⊎ σf\)\)', proof).group(1)
            conv = re.search(r's1_converse _ \((.*?)\) \(σ ⊎ σf\)', proof).group(1)
            link = re.search(r'rw \[(\S+)\] at hI', proof).group(1)
            post = re.search(r'obtain ⟨-, hpost⟩ := (.*?) σ σf hP hd hwf', proof, re.S).group(1)
            v, args = re.sub(r'\s+', ' ', post).split(' ', 1)
            rows.append(dict(name=name, stmt=stmt, frag=refl, frag2=conv, link=link, v=v, args=args))
        if rows and xx not in DONE:
            out[xx] = (rows, text)
    return out


def x86_files(stems):
    """Transfer stem -> [(file stem, text, theorem name, statement)]: the files X86<Xx>, X86Out<Xx> and X86Tight<Xx>."""
    out = {}
    for xx in stems:
        for kind in ('X86', 'X86Tight', 'X86Out'):
            p = os.path.join(S2B, f'{kind}{xx}.lean')
            if os.path.exists(p):
                text = read(p)
                out.setdefault(xx, []).extend((kind + xx, text, n, st) for n, (st, _) in theorems(text).items() if RUN.search(st))
    return out


def halts(r):
    bs, _ = binders(r['stmt'])
    keep = []
    for c, names, g in bs:
        if names[0] == 'a' or g.startswith("(σ' ") or names[0] in ('hs', 'hw'):
            continue
        keep.append((names, g))
    run = re.search(r'\(hs : Steps₂ (\(instL 0 .*?, σ ⊎ σf\)) \(\.ret a, σ\'\)\)', r['stmt'], re.S).group(1)
    name = r['name'].replace('value_typed', 'typed_halts')
    back = f'({r["link"]} ..)'
    text = (f'theorem {name} ' + '\n    '.join(g for _, g in keep) + f" :\n    ∃ a w σ', Steps₂ {run} (.ret a, σ') ∧ Atom.eval a = some w :=\n"
            f'  TH.halts_of_link ({r["frag"]}) ({r["frag2"]}) {back}\n    ({ALREADY.get(r["v"], r["v"] + ".tot")} {r["args"]}) hP hd hwf')
    return name, text, [n for names, _ in keep for n in names]


def total(name, stmt, hname, hargs, xx):
    bs, concl = binders(stmt)
    have = [n for _, names, _ in bs for n in names]
    expl = [n for c, names, _ in bs if c == '(' for n in names]
    m = RUN.match(concl)
    if not m:
        raise Refused(f'{name}: the conclusion does not open with the run')
    args = []
    for n in hargs:
        if (xx, n) in EXTRA:
            args.append(EXTRA[xx, n])
        elif n in have:
            args.append(n)
        elif n == 'hwf' and 'hw' in have:
            args.append('hw')
        else:
            args.append('(by first | assumption | omega)')
    head = stmt[:stmt.index(concl)]
    return (f"theorem {name}_total {head}∃ σ', {concl[m.end():]} := by\n"
            f"  obtain ⟨a, w, σ', hs, hwv⟩ := {hname} {' '.join(args)}\n"
            f"  exact ⟨σ', {name} {' '.join(expl)} a σ' w hs hwv⟩"), args


def code(stmt):
    """(Γ, the typed term, its arguments, the number of argument words) of the program that a x86 statement is about."""
    g, t = re.search(r'S3\.lower3u ilen \(lower2T (\S+) (\(.*?\)|\w+) \[\]\)\.2', stmt, re.S).groups()
    words = re.search(r'S3\.DriverCall \S+ \[(.*?)\] \(scaleMem', stmt, re.S).group(1)
    return g, t, t.strip('()').split()[1:], len(words.split(','))


def closure(mod, seen=None):
    """The modules of this project that mod imports, at any depth."""
    seen = set() if seen is None else seen
    p = os.path.join(HERE, *mod.split('.')) + '.lean'
    if mod not in seen and os.path.exists(p):
        seen.add(mod)
        for m in re.findall(r'^import (Brownfield\.\S+)', read(p), re.M):
            closure(m, seen)
    return seen


def rooms_audit(path, only):
    """An audit file that prints `rooms` of each program, its arguments 0; the answers are copied into tools/rooms.tsv (Cv, crc32_z, by hand)."""
    stems = programs()
    xs = x86_files(stems)
    out, body = ['import Brownfield.RoomTail', 'import Brownfield.S2B.X86Cv'], []
    for xx in stems:
        stem, xt, name, stmt = xs[xx][0]
        if ('Brownfield.S2B.TypedWj' in closure(f'Brownfield.S2B.{stem}')) != only:   # TypedWj and TypedEj declare the same names
            continue
        out.append(f'import Brownfield.S2B.{stem}')
        g, t, args, n = code(stmt)
        t0 = f'({t.strip("()").split()[0]} {" ".join("0" for _ in args)})' if args else t
        ns = re.search(r'^namespace (\S+)', xt, re.M).group(1)
        body.append(f'section\nnamespace {ns}\n' + '\n'.join(opens(xt)) +
                    f'\n#eval IO.println s!"ROOMS {xx} {{Brownfield.RT.rooms (lower2T {g} {t0} []).2 (lower2T {g} {t0} []).1 {n}}} {{(lower2T {g} {t0} []).2.length}}"\nend {ns}\nend')
    with open(path, 'w', encoding='utf-8') as f:
        f.write('\n'.join(dict.fromkeys(out)) + '\n\n' + '\n\n'.join(body) + '\n')


ROOMS = os.path.join(HERE, 'tools', 'rooms.tsv')
RES = re.compile(r' ∨\s*\(∃ j Wr, WN .*', re.S)


def rooms():
    return {l.split('\t')[0]: tuple(map(int, l.split('\t')[1:4])) for l in read(ROOMS).split('\n')[1:] if l}


def roomy(xx, stmt, room):
    """`<xx>_roomy`: the Boolean of RoomTail.lean on the program's code, its arguments left as variables."""
    g, t, args, n = code(stmt)
    ty = {}
    for _, names, text in binders(stmt)[0]:
        if ' : ' in text:
            ty.update({x: text[1:-1].split(' : ', 1)[1] for x in names})
    bs = ''.join(f' ({a} : {ty[a]})' for a in args)
    A, E, F = room
    return (f'set_option maxRecDepth 200000 in\n/-- Its code calls only in tail position; no block needs more than {E} words of ENV and {F} frame(s). -/\n'
            f'theorem {xx}_roomy{bs} :\n    RT.roomy {A} {E} {F} (lower2T {g} {t} []).2 (lower2T {g} {t} []).1 {n} = true := by\n  by_kernel')


def reaches(name, stmt, xx, room):
    """`<T>_reaches`: `<T>_total` given room, without its second alternative."""
    bs, concl = binders(stmt)
    expl = [n for c, names, _ in bs if c == '(' for n in names]
    lay = [names[0] for _, names, g in bs if g.endswith(': S3.Lay3}')][0]
    left, k = RES.subn('', concl[RUN.match(concl).end():])
    if k != 1 or not left.startswith('∃ mm, '):
        raise Refused(f'{name}: the conclusion is not `∃ mm, A ∨ (∃ j Wr, WN …)`')
    head = stmt[:stmt.index(concl)].rstrip()
    if not head.endswith(' :'):
        raise Refused(f'{name}: no colon before the conclusion')
    _, E, F = room
    return (f"theorem {name}_reaches {head[:-2]}\n    (hEnv : 8 * {E} ≤ {lay}.env0.toNat - {lay}.envLo.toNat) (hStk : 16 * ({F} + 2) + 8 ≤ {lay}.rsp0.toNat + 8 - {lay}.stkLo.toNat) :\n"
            f"    ∃ σ' mm, {left[6:]} := by\n"
            f"  obtain ⟨σ', h⟩ := {name}_total {' '.join(expl)}\n"
            f"  exact ⟨σ', WRD.left_of_noRes h (RT.roomy_noRes ({' '.join([xx + "_roomy"] + code(stmt)[2])}) rfl hEnv hStk)⟩")


def answers(name, stmt, xx, room):
    """musl's fixed __dn_expand: `<T>_reaches` without the premise that the reference function ends within its fuel (`walkM2_ends` proves it)."""
    t = reaches(name, stmt, xx, room)
    t = t[:t.index(' := by\n')]
    spec = 'DNS.dnSpecM2 (msgOf base fb en) en src space'
    for a, b in ((f'{name}_reaches', f'{name}_answers'), (' (n : Nat) (r : Int × List Int)', ''), (f' (hSpec : {spec} n = some r)', ''),
                 ("∃ σ' mm, ", f"∃ r σ' mm, {spec} (DNS.dnBoundM2 src space) = some r ∧\n      ")):
        if t.count(a) != 1:
            raise Refused(f'{name}: {a!r} occurs {t.count(a)} times')
        t = t.replace(a, b)
    expl = [n for c, names, _ in binders(stmt)[0] if c == '(' for n in names]
    args = ' '.join({'n': '_', 'hSpec': 'hr'}.get(a, a) for a in expl)
    return (f"\n\n/-- The same with no premise on the reference function: that it ends is proved (`walkM2_ends`). -/\n{t} := by\n"
            f"  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (DNS.walkM2_ends (msgOf base fb en) en src space hB1.1)\n"
            f"  obtain ⟨σ', mm, h⟩ := {name}_reaches {args} hEnv hStk\n  exact ⟨r, σ', mm, hr, h⟩")


def generate():
    stems = programs()
    room = rooms()
    xs = x86_files(stems)
    files, census = {}, []
    for xx, (rows, text) in stems.items():
        ths = xs.get(xx, [])
        lo = xx[0].lower() + xx[1:]
        imports = ['import Brownfield.RoomTail', 'import Brownfield.S2B.WRunOk', 'import Brownfield.S2B.X86CvTotal', f'import Brownfield.S2B.Transfer{xx}'] + sorted({f'import Brownfield.S2B.{s}' for s, _, _, _ in ths})
        ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
        hs = [halts(r) for r in rows]
        out = [f'/-\n  GENERATED by tools/mk_total.py (STATUS-vir row 991, PREDICTIONS-TOTAL-OF). Do not edit; regenerate.\n'
               f'  The program of Transfer{xx}.lean RETURNS on the domain of its value theorem, and its x86 theorems say so: no premise is about\n'
               f'  "every run that returns". With room for the numbers of `roomy` the exit out of room is gone too. Nothing bounds the steps.\n-/']
        out.append('\n'.join(imports))
        out.append(f'namespace {ns}\n' + '\n'.join(opens(text)) + '\nopen Brownfield')
        for (hname, htext, _), r in zip(hs, rows):
            out.append(('' if r['v'] in ALREADY else f'totalise {r["v"]}\n\n') + f'set_option maxRecDepth 200000 in\n/-- The run that `{r["name"]}` speaks of exists. -/\n{htext}')
        out.append(f'end {ns}')
        names = [f'{ns}.{h[0]}' for h in hs]
        for i, (stem, xt, name, stmt) in enumerate(ths):
            have = {n for _, ns, _ in binders(stmt)[0] for n in ns}
            pick = min(range(len(hs)), key=lambda i: sum(n not in have for n in hs[i][2]))
            xns = re.search(r'^namespace (\S+)', xt, re.M).group(1)
            body, args = total(name, stmt, f'{ns}.{hs[pick][0]}', hs[pick][2], xx)
            out.append(f'section\nnamespace {xns}\n' + '\n'.join(opens(xt)) + f'\n\n' + (roomy(lo, stmt, room[xx]) + '\n\n' if i == 0 else '') + f'/-- `{name}` with the run discharged. -/\n{body}\n\n/-- The compiled program REACHES {'its answer: the returned value, and the memory as the statement gives it' if name.endswith('_out') else 'a state with the value that it returns; nothing is said of memory'}. No run is assumed, and no other way to stop is left. -/\n{reaches(name, stmt, lo, room[xx])}{answers(name, stmt, lo, room[xx]) if name == 'dnM2_x86j_out' else ''}\n\nend {xns}\nend')
            if i == 0:
                names.append(f'{xns}.{lo}_roomy')
            names += [f'{xns}.{name}_total', f'{xns}.{name}_reaches'] + ([f'{xns}.{name}_answers'] if name == 'dnM2_x86j_out' else [])
            census.append((xx, name, [a for a in args if a.startswith('(by')]))
        out.append('\n'.join(f'#print axioms {n}' for n in names))
        files[f'Total{xx}.lean'] = '\n\n'.join(out) + '\n'
    return files, stems, xs, census


def main(argv):
    if '--rooms' in argv:
        rooms_audit(argv[argv.index('--rooms') + 1], '--wj' in argv)
        return 0
    files, stems, xs, census = generate()
    if '--list' in argv:
        for xx, (rows, _) in stems.items():
            print(xx, [(r['name'], r['v']) for r in rows], [n for _, _, n, _ in xs.get(xx, [])])
        for c in census:
            if c[2]:
                print('by tactic:', c)
        print(f'{len(files)} files, {sum(len(r) for r, _ in stems.values())} value theorems, {len(census)} x86 theorems')
        return 0
    if '--check' in argv:
        bad = [n for n, t in files.items() if not os.path.exists(os.path.join(S2B, n)) or read(os.path.join(S2B, n)) != t]
        print('mk_total --check: ' + ('EQUAL' if not bad else f'DIFFERS: {bad}'))
        return 1 if bad else 0
    d = argv[argv.index('--dry') + 1] if '--dry' in argv else S2B
    for n, t in files.items():
        with open(os.path.join(d, n), 'w', encoding='utf-8') as f:
            f.write(t)
    print(f'wrote {len(files)} files into {d}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
