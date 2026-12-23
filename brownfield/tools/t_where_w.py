"""t_where_w.py (row 816, PREDICTIONS-T-INTAG IT6): T's verdict on the W twins at the c-ares flags + --in-tag 2, over the 8 subsets of
the hardened three; for a REJECT, the instruction T was translating (the innermost `go` frame's `s`, block, index).
usage (from brownfield/): python3 -I tools/t_where_w.py tools/llvm2s1.py object-SUDO/unescape_fixed_w.O0.ll object-SUDO/unescape_w.O0.ll"""
import importlib.util, itertools, sys
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
n = 0
extra = {'retheap': True} if '--ret-heap' in sys.argv[2:] else {}   # row 817 (RH5): opt-in; without it, row 816's run unchanged
for f in [a for a in sys.argv[2:] if not a.startswith('--')]:
    src = open(f).read()
    for mj, pj, mf in itertools.product((False, True), repeat=3):
        kw = dict(layer=True, nodefault=True, capvar=True, heapcap=True, outtag=True, gepchain=True, intag=2,
                  movechk_join=mj, poison_join=pj, movechk_formed=mf, **extra)
        try:
            T.translate(src, **kw)
            print('%s mj=%d pj=%d mf=%d ACCEPTED' % (f, mj, pj, mf))
        except T.Reject as e:
            tb, where = e.__traceback__, None
            while tb is not None:
                fr = tb.tb_frame
                if fr.f_code.co_name == 'go':
                    where = (fr.f_locals.get('lab'), fr.f_locals.get('i'), fr.f_locals.get('s'))
                tb = tb.tb_next
            print('%s mj=%d pj=%d mf=%d REJECTED: %s | at %r' % (f, mj, pj, mf, e, where))
        n += 1
print('runs', n)
