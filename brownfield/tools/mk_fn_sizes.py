import importlib.util, re, sys
sys.dont_write_bytecode = True
B = sys.argv[1]
s = importlib.util.spec_from_file_location('mn', f'{B}/tools/mk_fn.py'); N = importlib.util.module_from_spec(s); s.loader.exec_module(N); F, T = N.F, N.T
stems, xs, rooms = N.data()
for wj, out in ((False, sys.argv[2]), (True, sys.argv[3])):
    imp, body = ['import Brownfield.FieldReads'], []
    for xx in stems:
        stem, xt, _, stmt = xs[xx][0]
        g, t, args, _ = T.code(stmt)
        if not args or ('Brownfield.S2B.TypedWj' in T.closure(f'Brownfield.S2B.{stem}')) != wj: continue
        lo = xx[0].lower() + xx[1:]
        imp.append(f'import Brownfield.S2B.Fn{xx}')
        ns = re.search(r'^namespace (\S+)', xt, re.M).group(1)
        low = f'(lower2T {g} ({t.strip("()").split()[0]} {" ".join("0" for _ in args)}) [])'
        body.append(f'section\nnamespace {ns}\n' + '\n'.join(T.opens(xt)) + f'\n#eval IO.println s!"FNSIZE {xx} {len(args)} fast {{(Brownfield.SZ.pieces (Brownfield.FR.optT {low}.2) (Brownfield.FR.optC {low}.1)).foldl (· + ·) 0}} fn {{(Brownfield.SZ.pieces {lo}FnT {lo}FnP).foldl (· + ·) 0}}"\nend {ns}\nend')
    open(out, 'w').write('\n'.join(imp) + '\n\n' + F.COUNT + '\n' + '\n\n'.join(body) + '\n')
