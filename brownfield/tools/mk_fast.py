#!/usr/bin/env python3
"""STATUS-vir row 995 (PREDICTIONS-FIELD-READS-ALL): the pass of Brownfield/FieldReads.lean on the 28 programs of the layer.

usage: python3 -I tools/mk_fast.py              write Brownfield/S2B/Fast<Xx>.lean, 27 files, and Brownfield/S2B/FastCheckA.lean and FastCheckB.lean
       python3 -I tools/mk_fast.py --dry DIR    write them into DIR
       python3 -I tools/mk_fast.py --check      rc 0 iff the files in the tree are a fresh generation
       python3 -I tools/mk_fast.py --sizes FILE [--wj]   an audit file that prints each program's instruction count before and after the pass
                                                         (--wj: the programs whose files import TypedWj, which cannot be in one file with the others)
For each `<T>_reaches` of tools/mk_total.py this writes `<T>_fast`: its statement with `FR.optT`, `FR.optC` around the program wherever the machine is meant (not in
the relation on values), and as its proof the proof of `<T>` with `FR.compile_x86_…_opt` (FieldReadsAll.lean) in place of `S3.B.G.compile_x86_…`. Where the proof of `<T>` does not
apply G, the proof of the theorem with the same statement in X86Gen, X86GenCS or X86GenCSj is taken. crc32_z's plain form is X86CvFast.lean, by hand.
Programs, terms and names are read from the files by tools/mk_total.py's own functions; nothing is typed here.
"""
import importlib.util
import os
import re
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_s = importlib.util.spec_from_file_location('mk_total', os.path.join(HERE, 'tools', 'mk_total.py'))
T = importlib.util.module_from_spec(_s)
_s.loader.exec_module(T)

COUNT = '''namespace Brownfield.SZ
open VIRC S3

/-- ctxOfB's sizing context, unchecked as ctxOfU has it: no count of instructions depends on an address. -/
def C0of (tbl : Table) : Ctx3 :=
  { ilen := fun _ => 1, chk := false, fault := 0, ovf := 0, res := 0, body := fun _ => 0, fix := fun i => (tbl[i]?.map (·.1)).getD false, tblLen := tbl.length }

/-- (the stub and the three exits, main, the table bodies): how many instructions each has. -/
def pieces (tbl : Table) (main : WCode) : List Nat :=
  let C := C0of tbl
  (entryStub 0 ++ exitCode stFault ++ exitCode stOvf ++ exitCode stRes).length :: (gen C 0 main).length :: tbl.map fun e => (gen C 0 e.2).length

def show2 (name : String) (A : Nat) (tbl : Table) (main : WCode) : String :=
  let a := pieces tbl main
  let b := pieces (FR.optT tbl) (FR.optC main)
  s!"SIZES {name} A={A} before={a.foldl (· + ·) 0} after={b.foldl (· + ·) 0} pieces-before={a} pieces-after={b}"

end Brownfield.SZ
'''


def sizes_audit(path, wj):
    stems = T.programs()
    xs = T.x86_files(stems)
    room = T.rooms()
    out, body = ['import Brownfield.FieldReads'], []
    if not wj:
        out.append('import Brownfield.S2B.X86Cv')
        cv = T.read(os.path.join(T.S2B, 'X86Cv.lean'))
        xs['Cv'] = [('X86Cv', cv, 'crc32_x86', T.theorems(cv)['crc32_x86'][0])]
        stems = {'Cv': None, **stems}
    for xx in stems:
        stem, xt, _, stmt = xs[xx][0]
        if ('Brownfield.S2B.TypedWj' in T.closure(f'Brownfield.S2B.{stem}')) != wj:
            continue
        out.append(f'import Brownfield.S2B.{stem}')
        g, t, args, _ = T.code(stmt)
        t0 = f'({t.strip("()").split()[0]} {" ".join("0" for _ in args)})' if args else t
        ns = re.search(r'^namespace (\S+)', xt, re.M).group(1)
        low = f'(lower2T {g} {t0} [])'
        body.append(f'section\nnamespace {ns}\n' + '\n'.join(T.opens(xt)) +
                    f'\n#eval IO.println (Brownfield.SZ.show2 "{xx}" {room[xx][0]} {low}.2 {low}.1)\nend {ns}\nend')
    with open(path, 'w', encoding='utf-8') as f:
        f.write('\n'.join(dict.fromkeys(out)) + '\n\n' + COUNT + '\n' + '\n\n'.join(body) + '\n')
    print(f'{len(body)} programs into {path}')


def prog(stmt):
    g, t, args, n = T.code(stmt)
    return f'(lower2T {g} {t} [])', args


def passed(text, low):
    """The text with the new program in place of the old one, but not in the relation on values."""
    keep = f'VIRC.B.VRel {low}.2'
    s = text.replace(keep, '\0').replace(f'{low}.2', f'(FR.optT {low}.2)').replace(f'{low}.1', f'(FR.optC {low}.1)').replace('\0', keep)
    if len(re.findall(r'lower2T', s)) != s.count(f'(FR.optT {low}.2)') + s.count(f'(FR.optC {low}.1)') + s.count(keep):
        raise T.Refused('an occurrence of the program that is neither passed nor in VRel')
    return s


def flat(s):
    return ' '.join(s.split())


def by_g(xt, name, stmt):
    """(the proof that applies G, the opens it needs, the module to import) for the theorem `name`."""
    proof = T.theorems(xt)[name][1]
    if 'S3.B.G.compile_x86_' in proof:
        return proof, [], None
    for stem in ('X86Gen', 'X86GenCS', 'X86GenCSj'):
        g = T.read(os.path.join(T.S2B, stem + '.lean'))
        for n, (st, pr) in T.theorems(g).items():
            if flat(st) == flat(stmt) and 'S3.B.G.compile_x86_' in pr:
                before = g[:g.index(f'theorem {n} ')]
                sect = before[max(before.rfind('\nsection\n'), before.rfind('\nnamespace ')):]
                return pr, T.opens(sect), stem
    raise T.Refused(f'{name}: no proof that applies G')


def fast(xx, lo, xt, name, stmt, hname, hargs, room):
    low, args = prog(stmt)
    st = T.reaches(name, stmt, lo, room)
    st = st[:st.index(' := by\n')].replace(f'theorem {name}_reaches ', f'theorem {name}_fast ', 1)
    tot, _ = T.total(name, stmt, hname, hargs, xx)
    halts = re.search(r"^  obtain ⟨a, w, σ', hs, hwv⟩ := .*$", tot, re.M).group(0)
    concl = T.binders(stmt)[1]
    concl = concl[T.RUN.match(concl).end():]
    proof, opens, stem = by_g(xt, name, stmt)
    line = "  intro a σ' w hs hwv\n"
    if proof.count(line) != 1 or len(re.findall(r'S3\.B\.G\.compile_x86_(?:noovf|mem) ', proof)) != 1:
        raise T.Refused(f'{name}: its proof is not of the form that this script carries')
    rm = ' '.join([f'{lo}_roomy'] + args)
    proof = re.sub(r'S3\.B\.G\.compile_x86_(noovf|mem) ', lambda m: f'FR.compile_x86_{m.group(1)}_opt (hroom := {rm}) (hn := rfl) (hEnv := hEnv) (hStk := hStk) ', proof.replace(line, ''))
    body = '\n'.join('  ' + l if l.strip() else l for l in proof.rstrip().split('\n'))
    return (f'{passed(st, low)} := by\n{halts}\n  have H : {passed(concl, low)} := by\n{body}\n'
            f'  exact ⟨σ\', WRD.left_of_noRes H (RT.roomy_noRes ((FR.roomy_opt _ _ _ _ _ _).trans ({rm})) rfl hEnv hStk)⟩'), opens, stem


def answers(name, stmt, lo, room):
    """`dnM2_x86j_out_answers` for the new program: no premise on the reference function."""
    low, _ = prog(stmt)
    t = T.answers(name, stmt, lo, room)
    for a, b in ((f'theorem {name}_answers ', f'theorem {name}_fast_answers '), (f':= {name}_reaches ', f':= {name}_fast ')):
        if t.count(a) != 1:
            raise T.Refused(f'{name}: {a!r} occurs {t.count(a)} times')
        t = t.replace(a, b)
    return passed(t, low)


CHECK = '''/-
  GENERATED by tools/mk_fast.py (STATUS-vir row 995). Do not edit; regenerate.
  Each `_fast` theorem says of the new program what `_reaches` says of the old one. Compared as terms, not as text:
  - `#pass_in new old`: put the pass around the program in old's statement, everywhere but in the relation on values, and it is new's statement;
  - `#pass_out new old`: take the pass out of new's statement, and it is old's. It does not see a place where the pass is missing; `#pass_in` does.
-/
'''

CHECKER = '''namespace Brownfield.FR
open Lean Elab Command Meta

/-- The statement about the new program: `optT` and `optC` around the program's two parts, but not inside VRel. -/
partial def passIn (e : Expr) : Expr := e.replace fun e =>
  if e.isAppOf ``VIRC.B.VRel then some e
  else if e.isAppOfArity ``Prod.snd 3 && e.appArg!.isAppOf ``VIRC.lower2T then some (mkApp (mkConst ``optT) e)
  else if e.isAppOfArity ``Prod.fst 3 && e.appArg!.isAppOf ``VIRC.lower2T then some (mkApp (mkConst ``optC) e)
  else none

/-- The statement without the pass. -/
partial def passOut (e : Expr) : Expr := e.replace fun e =>
  if e.isAppOfArity ``optT 1 || e.isAppOfArity ``optC 1 then some (passOut e.appArg!) else none

def same (how : String) (f : Expr → Expr) (g : Expr → Expr) (new old : Ident) : CommandElabM Unit := do
  let a ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo new
  let b ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo old
  let ta := f (← getConstInfo a).type
  let tb := g (← getConstInfo b).type
  if ta == tb then logInfo m!"{how} SAME {a}" else throwError "{how} DIFFERS {a}"

elab "#pass_in " n:ident o:ident : command => same "IN" id passIn n o
elab "#pass_out " n:ident o:ident : command => same "OUT" passOut id n o

end Brownfield.FR
'''


def generate():
    stems = T.programs()
    room = T.rooms()
    xs = T.x86_files(stems)
    files, names = {}, {False: [], True: []}
    for xx, (rows, text) in stems.items():
        lo = xx[0].lower() + xx[1:]
        ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
        hs = [T.halts(r) for r in rows]
        imports, parts, axs = ['import Brownfield.FieldReadsAll', f'import Brownfield.S2B.Total{xx}'], [], []
        wj = any('Brownfield.S2B.TypedWj' in T.closure(f'Brownfield.S2B.{s}') for s, _, _, _ in xs[xx])
        for stem, xt, name, stmt in xs[xx]:
            have = {n for _, bs, _ in T.binders(stmt)[0] for n in bs}
            pick = min(range(len(hs)), key=lambda i: sum(n not in have for n in hs[i][2]))
            xns = re.search(r'^namespace (\S+)', xt, re.M).group(1)
            body, opens, gen = fast(xx, lo, xt, name, stmt, f'{ns}.{hs[pick][0]}', hs[pick][2], room[xx])
            if gen:
                imports.append(f'import Brownfield.S2B.{gen}')
            ops = list(dict.fromkeys(T.opens(xt) + opens))
            says = 'its answer: the returned value, and the memory as the statement gives it' if name.endswith('_out') else 'a state with the value that it returns; nothing is said of memory'
            more = answers(name, stmt, lo, room[xx]) if name == 'dnM2_x86j_out' else ''
            parts.append(f'section\nnamespace {xns}\n' + '\n'.join(ops) + f'\n\n/-- `{name}_reaches` for the program after the pass: it REACHES {says}. -/\n{body}{more}\n\nend {xns}\nend')
            new = [(f'{xns}.{name}_fast', f'{xns}.{name}_reaches')] + ([(f'{xns}.{name}_fast_answers', f'{xns}.{name}_answers')] if more else [])
            names[wj] += new
            axs += [a for a, _ in new]
        files[f'Fast{xx}.lean'] = (f'/-\n  GENERATED by tools/mk_fast.py (STATUS-vir row 995, PREDICTIONS-FIELD-READS-ALL). Do not edit; regenerate.\n'
                                  f'  The program of Transfer{xx}.lean without the copies of its field reads (FieldReads.lean) answers as the old one does, in the same room.\n-/\n'
                                  + '\n'.join(dict.fromkeys(imports)) + '\n\n' + '\n\n'.join(parts) + '\n\n' + '\n'.join(f'#print axioms {a}' for a in axs) + '\n')
        names[wj].append(xx)
    for wj, stem in ((False, 'FastCheckA'), (True, 'FastCheckB')):   # two files: TypedWj and TypedEj declare the same names
        mods = [n for n in names[wj] if isinstance(n, str)]
        pairs = [n for n in names[wj] if not isinstance(n, str)]
        files[stem + '.lean'] = (CHECK + 'import Lean.Elab.Command\n' + '\n'.join(f'import Brownfield.S2B.Fast{x}' for x in mods) + '\n\n' + CHECKER + '\n'
                                 + '\n'.join(f'#pass_in {a} {b}\n#pass_out {a} {b}' for a, b in pairs) + '\n')
    return files, sum(not isinstance(n, str) for w in names.values() for n in w)


def main(argv):
    if '--sizes' in argv:
        sizes_audit(argv[argv.index('--sizes') + 1], '--wj' in argv)
        return 0
    files, n = generate()
    if '--check' in argv:
        bad = [f for f, t in files.items() if not os.path.exists(os.path.join(T.S2B, f)) or T.read(os.path.join(T.S2B, f)) != t]
        print('mk_fast --check: ' + ('EQUAL' if not bad else f'DIFFERS: {bad}'))
        return 1 if bad else 0
    d = argv[argv.index('--dry') + 1] if '--dry' in argv else T.S2B
    for f, t in files.items():
        with open(os.path.join(d, f), 'w', encoding='utf-8') as h:
            h.write(t)
    print(f'wrote {len(files)} files with {n} theorems into {d}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
