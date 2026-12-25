#!/usr/bin/env python3
"""STATUS-vir row 997 (PREDICTIONS-PARAMS): Brownfield/S2B/Fn<Xx>.lean for each program that takes scalar arguments: ONE program for all their values.

usage: python3 -I tools/mk_fn.py            write the files
       python3 -I tools/mk_fn.py --dry DIR  write them into DIR
       python3 -I tools/mk_fn.py --check    rc 0 iff the files in the tree are a fresh generation
For each such program: its table `<xx>FnT` and its main code `<xx>FnP`, closed terms; `<xx>FnT_eq`, `<xx>FnP_eq`, by the kernel with the scalars left as variables: they are the compiled program after the pass
of FieldReads.lean, once the scalars are put in; and for each `<T>_reaches` of tools/mk_total.py the theorem `<T>_fn`: the machine's premises speak of `<xx>FnT` and `<xx>FnP`, the caller passes the
scalars as words behind the capabilities, above env0; the room below it is the old program's. The proof is the old x86 proof with `PA.compile_x86_…_fn` (ParamsX86.lean) in place of G.
Statements, names, terms and arguments are read from the files by the functions of mk_total.py and mk_fast.py.
"""
import importlib.util
import os
import re
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_s = importlib.util.spec_from_file_location('mk_fast', os.path.join(HERE, 'tools', 'mk_fast.py'))
F = importlib.util.module_from_spec(_s)
_s.loader.exec_module(F)
T = F.T
HALTS = {'Cv': 'Brownfield.S2BX'}   # crc32_z's halting theorem was written by hand, in another namespace than its transfer theorem


def data():
    """mk_total.py's programs and x86 theorems, with crc32_z's plain form, whose x86 theorem stands in X86Cv.lean."""
    done, T.DONE = T.DONE, set()
    stems = T.programs()
    T.DONE = done
    return stems, T.x86_files(stems), T.rooms()


def fn(xx, lo, xt, name, stmt, hname, hargs, room):
    low, args = F.prog(stmt)
    A, E, Fr = room
    k = len(args)
    words = re.search(r'S3\.DriverCall \S+ \[(.*?)\] \(scaleMem', stmt, re.S).group(1)
    more = ''.join(f', BitVec.ofInt 64 {a}' for a in args)

    def new(s):
        keep = f'VIRC.B.VRel {low}.2'
        s = s.replace(keep, '\0').replace(f'{low}.2', f'{lo}FnT').replace(f'{low}.1', f'{lo}FnP').replace('\0', keep)
        if s.count('lower2T') != s.count(keep):
            raise T.Refused(f'{name}: the program is named in another way')
        return s.replace(f'[{words}]', f'[{words}{more}]')
    st = T.reaches(name, stmt, lo, room)
    st = new(st[:st.index(' := by\n')]).replace(f'theorem {name}_reaches ', f'theorem {name}_fn ', 1)
    if st.count(f'[{words}{more}]') != 1:
        raise T.Refused(f'{name}: the first environment')
    tot, _ = T.total(name, stmt, hname, hargs, xx)
    halts = re.search(r"^  obtain ⟨a, w, σ', hs, hwv⟩ := .*$", tot, re.M).group(0)
    concl = T.binders(stmt)[1]
    concl = new(concl[T.RUN.match(concl).end():])
    proof, opens, stem = F.by_g(xt, name, stmt)
    line = "  intro a σ' w hs hwv\n"
    if proof.count(line) != 1 or len(re.findall(r'S3\.B\.G\.compile_x86_(?:noovf|mem) ', proof)) != 1:
        raise T.Refused(f'{name}: its proof is not of the form that this script carries')
    a = ' '.join(args)
    given = f"(hT' := {lo}FnT_eq {a}) (hPin := {lo}FnP_eq {a}) (hPok := {lo}FnP_ok) (hroom := {lo}FnP_roomy) (hn := rfl) (hEnv := hEnv) (hStk := hStk)"
    proof = re.sub(r'S3\.B\.G\.compile_x86_(noovf|mem) ', lambda m: f'PA.compile_x86_{m.group(1)}_fn {given} ', proof.replace(line, ''))
    body = '\n'.join('  ' + l if l.strip() else l for l in proof.rstrip().split('\n'))
    return (f'{st} := by\n{halts}\n  have H : {concl} := by\n{body}\n'
            f"  exact ⟨σ', WRD.left_of_noRes H (RT.roomy_noRes {lo}FnP_roomy rfl hEnv hStk)⟩"), opens, stem


def answers(name, stmt, lo, room):
    """musl's fix: `dnM2_x86j_out_fn` without the premise that the reference function ends within its fuel, as mk_total.py has it for `_reaches`."""
    low, args = F.prog(stmt)
    words = re.search(r'S3\.DriverCall \S+ \[(.*?)\] \(scaleMem', stmt, re.S).group(1)
    t = T.answers(name, stmt, lo, room)
    keep = f'VIRC.B.VRel {low}.2'
    t = t.replace(keep, '\0').replace(f'{low}.2', f'{lo}FnT').replace(f'{low}.1', f'{lo}FnP').replace('\0', keep)
    for a, b in ((f'theorem {name}_answers ', f'theorem {name}_fn_answers '), (f':= {name}_reaches ', f':= {name}_fn '),
                 (f'[{words}]', f'[{words}' + ''.join(f', BitVec.ofInt 64 {a}' for a in args) + ']')):
        if t.count(a) != 1:
            raise T.Refused(f'{name}: {a!r} occurs {t.count(a)} times')
        t = t.replace(a, b)
    return t


def program(xx, lo, stmt, room):
    """The closed program and what the kernel says of it."""
    g, t, args, n = T.code(stmt)
    head = t.strip('()').split()[0]
    A, E, Fr = room
    k = len(args)
    low = lambda v: f'(lower2T {g} ({head} {" ".join(v)}) [])'
    marks = [str(1000001 + 2 * i) for i in range(k)]
    W = lambda v: '[' + ', '.join(f'BitVec.ofInt 64 {x}' for x in v) + ']'
    r = 'set_option maxRecDepth 200000 in\n'
    a = ' '.join(args)
    return f'''/-- Its table: the same for every value of {', '.join(args)}. -/
def {lo}FnT : Table := FR.optT {low(["0"] * k)}.2

/-- Its main code, with a read behind the first environment where {", ".join(args)} {"is" if k == 1 else "are"} used. Found at {"a marker value" if k == 1 else "marker values"}; `{lo}FnP_eq` is what says that it is right. -/
def {lo}FnP : WCode := PA.outC {W(marks)} {n} (FR.optC {low(marks)}.1)

{r}theorem {lo}FnT_eq ({a} : Int) : {lo}FnT = FR.optT {low(args)}.2 := by by_kernel

{r}theorem {lo}FnP_eq ({a} : Int) : PA.inC {W(args)} {n} {lo}FnP = FR.optC {low(args)}.1 := by by_kernel

{r}theorem {lo}FnP_ok : PA.okC {k} {n} {lo}FnP = true := by by_kernel

{r}/-- The room is the old program's: {E} words of ENV and {Fr} frame(s). The widest block is in the table, which did not change. -/
theorem {lo}FnP_roomy : RT.roomy {A} {E} {Fr} {lo}FnT {lo}FnP {n + k} = true := by by_kernel'''


def generate():
    stems, xs, rooms = data()
    files, n = {}, 0
    for xx, (rows, text) in stems.items():
        if not T.code(xs[xx][0][3])[2]:
            continue
        lo = xx[0].lower() + xx[1:]
        ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
        hs = [T.halts(r) for r in rows]
        imports, parts, axs = ['import Brownfield.ParamsX86', f'import Brownfield.S2B.{"X86CvTotal" if xx == "Cv" else "Total" + xx}', 'import Brownfield.S2B.WRunOk'], [], []
        for i, (stem, xt, name, stmt) in enumerate(xs[xx]):
            have = {b for _, bs, _ in T.binders(stmt)[0] for b in bs}
            pick = min(range(len(hs)), key=lambda j: sum(b not in have for b in hs[j][2]))
            xns = re.search(r'^namespace (\S+)', xt, re.M).group(1)
            body, opens, gen = fn(xx, lo, xt, name, stmt, HALTS.get(xx, ns) + f'.{hs[pick][0]}', hs[pick][2], rooms[xx])
            imports += [f'import Brownfield.S2B.{gen}'] if gen else []
            ops = list(dict.fromkeys(T.opens(xt) + opens))
            says = 'its answer: the returned value, and the memory as the statement gives it' if name.endswith('_out') else 'a state with the value that it returns; nothing is said of memory'
            parts.append(f'section\nnamespace {xns}\n' + '\n'.join(ops) + '\n\n' + (program(xx, lo, stmt, rooms[xx]) + '\n\n' if i == 0 else '')
                         + f'/-- **{name}_fn.** ONE program, for all values of {", ".join(T.code(stmt)[2])} that the premises admit: it REACHES {says}. -/\n{body}\n\nend {xns}\nend')
            axs += ([f'{xns}.{lo}FnP_eq'] if i == 0 else []) + [f'{xns}.{name}_fn']
            n += 1
            if name == 'dnM2_x86j_out':
                parts[-1] = parts[-1].replace(f'\n\nend {xns}\nend', answers(name, stmt, lo, rooms[xx]) + f'\n\nend {xns}\nend')
                axs.append(f'{xns}.{name}_fn_answers')
                n += 1
        files[f'Fn{xx}.lean'] = (f'/-\n  GENERATED by tools/mk_fn.py (STATUS-vir row 997, PREDICTIONS-PARAMS). Do not edit; regenerate.\n'
                                 f'  The program of Transfer{xx}.lean after the pass of FieldReads.lean, with its scalar arguments passed by the caller and no longer constants in the code.\n-/\n'
                                 + '\n'.join(dict.fromkeys(imports)) + '\n\n' + '\n\n'.join(parts) + '\n\n' + '\n'.join(f'#print axioms {a}' for a in axs) + '\n')
    return files, n


def main(argv):
    files, n = generate()
    if '--check' in argv:
        bad = [f for f, t in files.items() if not os.path.exists(os.path.join(T.S2B, f)) or T.read(os.path.join(T.S2B, f)) != t]
        print('mk_fn --check: ' + ('EQUAL' if not bad else f'DIFFERS: {bad}'))
        return 1 if bad else 0
    d = argv[argv.index('--dry') + 1] if '--dry' in argv else T.S2B
    for f, t in files.items():
        with open(os.path.join(d, f), 'w', encoding='utf-8') as h:
            h.write(t)
    print(f'wrote {len(files)} files with {n} theorems into {d}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
