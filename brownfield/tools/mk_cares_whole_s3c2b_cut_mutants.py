"""mk_cares_whole_s3c2b_cut_mutants.py TOOLS OUTDIR — drive mk_cares_whole_s3c2b_cut.py's refusal arms (row 801 S3c-2b ARM B).

Each counted case must end as predicted (a refusal exits 2 with its own reason; a control passes); rc 0 iff all do.
- the LIVE arm, on T's term: a b51 cut at E,9 (before a join's toIntU, which reads the trunc bound before the join);
- the join-side-goal arm, on a SYNTHETIC stretch, with its control.
REACHABILITY (printed, not counted): a b51 cut at E,10, aimed at the join arm through T's term, is refused by the LIVE arm first.
On T's term every LIVE-clean cut is a store at least three bindings past its join, so the join arm cannot be reached there."""
import io
import os
import sys
import contextlib

TOOLS = sys.argv[1]
OUT = sys.argv[2]
sys.path.insert(0, TOOLS)
import mk_cares_whole_s3c2b_cut as m  # noqa: E402

base = dict(m.BLOCKS)
for name, cuts in (('REACHABILITY E,10 (aimed at the join arm)', ['E,6', 'E,10', 'E,19', 'E,19,E']),):
    m.BLOCKS.update({51: (base[51][0], base[51][1], base[51][2], cuts)})
    m._split_cache.clear()
    err = io.StringIO()
    with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
        try:
            m.main(['x', '--probe', '--only', '51', '--name', 'Reach', '--outdir', os.path.join(OUT, 'reach')])
            rc = 0
        except SystemExit as e:
            rc = e.code
    arm = 'LIVE' if 'LIVE is' in err.getvalue() else ('join' if 'side goal open' in err.getvalue() else 'none')
    print('%s: rc=%s, refused by the %s arm (not counted) %s' % (name, rc, arm, err.getvalue().strip()[:160]))
m.BLOCKS.clear()
m.BLOCKS.update(base)
cases = [
    ('LIVE not the state and fix atom', {51: (base[51][0], base[51][1], base[51][2], ['E,6', 'E,9', 'E,19', 'E,19,E'])},
     'LIVE is'),
]
fails = 0
for i, (name, patch, needle) in enumerate(cases):
    m.BLOCKS.clear()
    m.BLOCKS.update(base)
    m.BLOCKS.update(patch)
    m._split_cache.clear()
    err = io.StringIO()
    rc = None
    with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
        try:
            m.main(['x', '--probe', '--only', '51', '--name', 'Mut%d' % i, '--outdir', os.path.join(OUT, 'm%d' % i)])
            rc = 0
        except SystemExit as e:
            rc = e.code
    ok = rc == 2 and needle in err.getvalue()
    fails += not ok
    print('%s %s: rc=%s %s' % ('RED-AS-PREDICTED' if ok else 'NOT-RED', name, rc, err.getvalue().strip()[:160]))
total = len(cases)
# the join arm on a synthetic stretch (T's own term never reaches it: every LIVE-clean cut is a store at least 3 bindings past
# a join): a join one binding before the cut must be refused; the same join 3 bindings before the last binding must pass.
real_split = m.split
for name, kinds, want_refuse in (('join 1 binding before the cut', ['letOp:x', 'letE:join', 'letOp:y'], True),
                                 ('join 3 bindings before the last (control)', ['letE:join', 'a', 'b', 'c'], False)):
    total += 1
    m.split = lambda k, p, kinds=kinds: (kinds, '') if p else ([], '')
    err = io.StringIO()
    with contextlib.redirect_stderr(err):
        try:
            n = m.rounds(51, '', 'E,%d' % len(kinds))
            rc = 0
        except SystemExit as e:
            rc = e.code
    refused = rc == 2 and 'side goal open' in err.getvalue()
    ok = refused == want_refuse
    fails += not ok
    print('%s %s: rc=%s %s' % ('AS-PREDICTED' if ok else 'NOT-AS-PREDICTED', name, rc, err.getvalue().strip()[:160]))
m.split = real_split
print('mutants: %d of %d as predicted' % (total - fails, total))
sys.exit(1 if fails else 0)
