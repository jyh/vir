"""mkargs.py BROWNFIELD OUTA OUTB: for each program with scalar arguments: is its table the same for all of them (by the kernel, arguments free)? And how many immediates of its main code move with them."""
import importlib.util, re, sys
sys.dont_write_bytecode = True
B = sys.argv[1]
s = importlib.util.spec_from_file_location('mf', f'{B}/tools/mk_fast.py'); F = importlib.util.module_from_spec(s); s.loader.exec_module(F); T = F.T
stems = T.programs(); xs = T.x86_files(stems)
cv = T.read(f'{T.S2B}/X86Cv.lean'); xs['Cv'] = [('X86Cv', cv, 'crc32_x86', T.theorems(cv)['crc32_x86'][0])]
COUNT = '''
namespace Brownfield.AG
open VIRC
def immsO : WOpd → List W
  | .slice _ _ => [] | .imm ws => ws | .arith _ a b => immsO a ++ immsO b | .bnot a => immsO a | .cat a b => immsO a ++ immsO b
  | .take _ a => immsO a | .drop _ a => immsO a | .tag _ _ a => immsO a
def imms : WCode → List W
  | .ret o => immsO o | .letE a b => imms a ++ imms b | .load _ i c => immsO i ++ imms c | .store _ i v c => immsO i ++ immsO v ++ imms c
  | .app f x => immsO f ++ immsO x | .ite o a b => immsO o ++ imms a ++ imms b | .case o _ _ a b => immsO o ++ imms a ++ imms b
  | .mop _ os c => os.flatMap immsO ++ imms c
def moved (f g : List W) : List (W × W) := (f.zip g).filter fun x => x.1 ≠ x.2
end Brownfield.AG
'''
for wj, out in ((False, sys.argv[2]), (True, sys.argv[3])):
    imp, body, n = ['import Brownfield.RoomTail'], [], 0
    for xx in xs:
        stem, xt, _, stmt = xs[xx][0]
        if ('Brownfield.S2B.TypedWj' in T.closure(f'Brownfield.S2B.{stem}')) != wj: continue
        g, t, args, _ = T.code(stmt)
        if not args: continue
        imp.append(f'import Brownfield.S2B.{stem}'); n += 1
        head = t.strip('()').split()[0]
        low = lambda a: f'(lower2T {g} ({head} {" ".join(a)}) [])'
        z = ['0'] * len(args)
        m1 = [str(1000001 + 2 * i) for i in range(len(args))]; m2 = [str(2000001 + 2 * i) for i in range(len(args))]
        ns = re.search(r'^namespace (\S+)', xt, re.M).group(1)
        body.append(f'section\nnamespace {ns}\n' + '\n'.join(T.opens(xt)) + f'''
set_option maxRecDepth 200000 in
theorem ag_{xx} ({" ".join(args)} : Int) : {low(args)}.2 = {low(z)}.2 := by by_kernel
#eval IO.println s!"ARGS {xx} {len(args)} moved {{(Brownfield.AG.moved (Brownfield.AG.imms {low(m1)}.1) (Brownfield.AG.imms {low(m2)}.1)).map fun x => x.1.toNat}} of {{(Brownfield.AG.imms {low(m1)}.1).length}}"
end {ns}
end''')
    open(out, 'w').write('\n'.join(dict.fromkeys(imp)) + '\n' + COUNT + '\n' + '\n\n'.join(body) + '\n')
    print(n, 'programs', out.split('/')[-1])
