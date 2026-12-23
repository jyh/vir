#!/usr/bin/env python3
"""shim_929.py — STATUS-vir row 929 CL14: tools/chain_logs_at.py's controls, each in its own process (the shim truncates
chain_logs.CHAINS in place, so no two calls share an import).
  E1-E2 at K = len(CHAINS) the shim prints byte-identical to chain_logs.py for `--chains N` and `--late --chains N`;
  L1 at K = 19 `--late` runs, rc 0 (LATE's entries for chains 20 and 24 dropped); L2 its mutant without the LATE filter is
  REFUSED rc 5 (`LATE names … no declared chain`); R1-R2 K = 0 and K = N + 1 REFUSED rc 5.
  A leading P (row 930, PREDICTIONS-CHAIN-LOGS-930) runs every child as if only the first P chains were declared
  (chain_logs_at.pin(P) before its target), so a stored run made at P chains regenerates after more are appended; with no P,
  unchanged. LIMIT: pinned, E1-E2 compare the shim with chain_logs.main on the same pinned module, so they hold by
  construction; they test the shim only unpinned. L2 needs P ≥ 20: below it the pin has already dropped LATE's chain-20
  entry, so the mutant has nothing to refuse (P = 19 reads L2 NOT AS NAMED, 5 of 6).
usage (from brownfield/): python3 -I -B object-NEXT887/row929/shim_929.py [P]   (rc 0 iff all hold)"""
import os
import subprocess
import sys

BF = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TOOL = os.path.join(BF, 'tools', 'chain_logs.py')
SHIM = os.path.join(BF, 'tools', 'chain_logs_at.py')
FILTER = "    for t in [t for t in C.LATE if t not in titles]:\n        del C.LATE[t]\n"
PIN = None
PRE = ('import sys\nsys.path.insert(0, %r)\nsys.dont_write_bytecode = True\nimport chain_logs_at as A\nA.pin(%d)\n')
DIRECT = ('import chain_logs as C\nsys.argv = %r\ntry:\n    rc = C.main(sys.argv)\nexcept C.Refuse as e:\n'
          '    print("REFUSED: %%s" %% e)\n    rc = 5\nsys.exit(rc)\n')
SHIMRUN = 'import runpy\nsys.argv = %r\nrunpy.run_path(%r, run_name="__main__")\n'


def run(argv):
    if PIN is not None:
        pre = PRE % (os.path.dirname(TOOL), PIN)
        if argv[0] == '-c':
            argv = ['-c', pre + argv[1]]
        elif argv[0] == TOOL:
            argv = ['-c', pre + DIRECT % ([TOOL] + argv[1:],)]
        else:
            argv = ['-c', pre + SHIMRUN % (argv, argv[0])]
    p = subprocess.run([sys.executable, '-I', '-B'] + argv, capture_output=True, text=True, cwd=BF)
    return p.returncode, p.stdout + p.stderr


def mutant(args):
    """the shim with its LATE filter removed, run in a fresh process"""
    src = open(SHIM, encoding='utf-8').read()
    if src.count(FILTER) != 1:
        return None, 'ANCHOR COUNT %d' % src.count(FILTER)
    code = ('import sys; sys.argv = %r; src = open(%r, encoding="utf-8").read().replace(%r, "    pass\\n"); '
            'exec(compile(src, %r, "exec"), {"__name__": "__main__", "__file__": %r})') % (
        ['chain_logs_at.py'] + args, SHIM, FILTER, SHIM, SHIM)
    return run(['-c', code])


def main():
    global PIN
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and not sys.argv[1].isdigit()):
        print('usage: shim_929.py [P]')
        return 2
    if len(sys.argv) == 2:
        PIN = int(sys.argv[1])
    rc, out = run(['-c', 'import sys; sys.path.insert(0, %r); import chain_logs as C; print(len(C.CHAINS))'
                   % os.path.dirname(TOOL)])
    n = int(out.strip())
    bad = 0
    for name, args in (('E1', ['--chains', str(n)]), ('E2', ['--late', '--chains', str(n)])):
        r1, o1 = run([TOOL] + args)
        r2, o2 = run([SHIM, str(n)] + args)
        ok = r1 == r2 == 0 and o1 == o2
        bad += not ok
        print('%s K=%d %-22s direct rc=%d, shim rc=%d, %s' % (name, n, ' '.join(args), r1, r2,
                                                           'IDENTICAL' if o1 == o2 else 'DIFFER'))
    r, o = run([SHIM, '19', '--late', '--chains', '19'])
    ok = r == 0 and o.rstrip('\n').endswith('logs taken in 1 chains; 14 numbers a LIMIT in 4 chains')
    bad += not ok
    print('L1 K=19 --late rc=%d last=[%s]' % (r, o.rstrip('\n').split('\n')[-1]))
    r, o = mutant(['19', '--late', '--chains', '19'])
    ok = r == 5 and 'LATE names' in o and 'which is no declared chain' in o
    bad += not ok
    print('L2 mutant (no LATE filter) K=19 --late rc=%s [%s] %s' % (r, o.strip().split('\n')[0], 'REFUSED as named'
                                                                    if ok else 'NOT AS NAMED'))
    for name, k in (('R1', '0'), ('R2', str(n + 1))):
        r, o = run([SHIM, k, '--late'])
        ok = r == 5 and o.startswith('REFUSED: chain_logs_at.py takes K in 1..%d first' % n)
        bad += not ok
        print('%s K=%s rc=%d [%s]' % (name, k, r, o.strip()))
    print('shim_929: %d of 6 hold' % (6 - bad))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
