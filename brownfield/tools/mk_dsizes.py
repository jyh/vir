"""mk_dsize.py FIELDREADS OUT: the sizes of DEFLATE and the router before and after the pass, the pass's text taken verbatim from FieldReads.lean."""
import importlib.util, sys, os
t = open(sys.argv[1], encoding='utf-8').read()
a, b = t.index('def mkTake'), t.index('/-! ## Operands')
p = t[a:b]
tool = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(sys.argv[1]))), 'tools', 'mk_fast.py')
sys.dont_write_bytecode = True
s = importlib.util.spec_from_file_location('mf', tool)
m = importlib.util.module_from_spec(s)
s.loader.exec_module(m)
c = m.COUNT
assert c.count('chk := false') == 1
out = ('import K7.DriverKS\nimport K7.RouterProved\n\nnamespace Brownfield.FR\nopen VIRC\n' + p + 'end Brownfield.FR\n\n'
       + c.replace('def C0of (tbl : Table)', 'def C0of (b : Bool) (tbl : Table)').replace('chk := false', 'chk := b')
          .replace('def pieces (tbl', 'def pieces (b : Bool) (tbl').replace('C0of tbl', 'C0of b tbl')
          .replace('(A : Nat) (tbl', '(A : Nat) (b : Bool) (tbl').replace('pieces tbl main', 'pieces b tbl main').replace('pieces (FR', 'pieces b (FR')
          .replace('let a := pieces', 'let x := pieces').replace('let b := pieces', 'let y := pieces').replace('{a.fold', '{x.fold').replace('{b.fold', '{y.fold')
          .replace('before={a}', 'before={x}').replace('after={b}', 'after={y}')
       + '\nopen VIRC VIRL1 VIRL2 VIRDeflate VIRDeflate.Step Brownfield.SZ\n'
       + '\n'.join(f'#eval IO.println (show2 "{n}" 2 {b} (lower2T [tcap] {t} []).2 (lower2T [tcap] {t} []).1)'
                   for n, b, t in [('deflate', 'true', 'stepT'), ('router', 'true', 'VIRL3.F'), ('routeru', 'false', 'VIRL3.F')]) + '\n')
open(sys.argv[2], 'w', encoding='utf-8').write(out)
