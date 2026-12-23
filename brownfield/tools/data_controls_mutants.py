#!/usr/bin/env python3
"""data_controls_mutants.py WORK: row 1130: do the controls on the data of s4/cares_own.py and s4/sudo_short.py that this row added
each reach the clause they were written for? Each MUTANT is the script's text with ONE clause taken out of its unchecked judgement
(`says`), run as the script runs (the same images, the same inputs; nothing in the tree is written); the kinds of changed run that the
mutant then ACCEPTS are printed with their numbers.
usage: python3 -I -B tools/data_controls_mutants.py WORK      (any cwd; WORK must not exist; six runs of a few seconds each)

Expected, and the exit code says whether it came:
  cares, the verdict taken out:        the two kinds "the return rewritten as FAULT" accept every run, no other kind accepts one;
  cares, the answer taken out:         "off the bug, the answer one more" accepts every run; "on the bug, the answer one less" accepts
                                       NONE, for the judgement on the bug asks the answer a second time (the room and one);
  cares, "the cells are the bytes" out: "the first cell of the buffer changed" accepts every run; the kinds that change a cell at or
                                       behind the room, or in front, accept none (other clauses refuse them);
  sudo, the answer taken out:          "the answer 0 for 1" accepts every run, no other kind accepts one;
  sudo, the answer words taken out:    "the second answer word 1 for 0" accepts every run, no other kind accepts one;
  cares, both answer clauses taken out (row 1134): "off the bug, the answer one more" AND "on the bug, the answer one less" accept
                                       every run, no other kind accepts one: the second kind is reached by its two clauses together.
LIMITS: a mutant shows that a control is the only thing between its clause and a green line; it is the script's judgement that is
mutated, never a run of the image; the clauses that follow from others (see the header of s4/cares_own.py) have no mutant that a
control could catch alone, and none is tried here; Rosetta 2, as the scripts."""
import contextlib
import io
import os
import re
import sys

sys.dont_write_bytecode = True
tools = os.path.dirname(os.path.abspath(__file__))
s4 = os.path.join(os.path.dirname(tools), 's4')
CS = "        return r[0] == 'DONE' and r[1] == (len(o) if E[i][1] else 4294967295) and r[2] == dict(enumerate(o)) and not r[3]\n"
SS = "        return r[0] == 'DONE' and r[1] == 1 and r[4] == ('2', '0') and r[2] == dict(enumerate(cells)) and not r[3]\n"
FA, AL, AM, C0 = ('on the bug, without checks, the return rewritten as FAULT', 'the same, the answer one less, the room', 'off the bug, the answer one more, both programs',
                  'the first cell of the buffer changed, the unchecked runs on the bug and both programs off it')
FO = 'off the bug, the return rewritten as FAULT, both programs'
MUTANTS = (
    ('cares, the verdict taken out', 'cares_own.py', CS, CS.replace("r[0] == 'DONE' and ", ''), {FA, FO}),
    ('cares, the answer taken out', 'cares_own.py', CS, CS.replace('r[1] == (len(o) if E[i][1] else 4294967295) and ', ''), {AM}),
    ('cares, "the cells are the bytes" taken out', 'cares_own.py', CS, CS.replace('r[2] == dict(enumerate(o)) and ', ''), {C0}),
    ('sudo, the answer taken out', 'sudo_short.py', SS, SS.replace('r[1] == 1 and ', ''), {'without checks, the answer 0 for 1'}),
    ('sudo, the answer words taken out', 'sudo_short.py', SS, SS.replace("r[4] == ('2', '0') and ", ''), {'without checks, the second answer word 1 for 0'}),
    ('cares, both answer clauses taken out', 'cares_own.py', CS, CS.replace('r[1] == (len(o) if E[i][1] else 4294967295) and ', ''), {AM, AL},
     ('says(r, i, E[i][0]) and r[1] == room[i] + 1 and ', 'says(r, i, E[i][0]) and ')),
)


def kinds(out):
    """the line of the controls on the data: {kind: (accepted, of)}"""
    line = [l for l in out.split('\n') if 'controls on the data (row 1123)' in l]
    assert len(line) == 1, len(line)
    d = {}
    for part in line[0].split('accepted: ', 1)[1].split('; '):
        g = re.fullmatch(r'(.*) (\d+) of (\d+)', part)
        assert g, part
        d[g.group(1)] = (int(g.group(2)), int(g.group(3)))
    return d


def run(script, old, new, work, more=()):
    path = os.path.join(s4, script)
    src = open(path, encoding='utf-8').read()
    assert src.count(old) == 1 and old != new, (script, src.count(old))
    text = src.replace(old, new)
    for o2, n2 in more:   # a mutant of two clauses (row 1134): the second edit, at an anchor that occurs once
        assert text.count(o2) == 1 and o2 != n2, (script, text.count(o2))
        text = text.replace(o2, n2)
    g = {'__name__': 'mutant', '__file__': path}
    keep_argv, keep_path = list(sys.argv), list(sys.path)
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            exec(compile(text, path, 'exec'), g)
            rc = g['main'](work)
    finally:
        sys.argv[:], sys.path[:] = keep_argv, keep_path
    return rc, kinds(buf.getvalue())


def main(work):
    os.makedirs(work)
    ok = True
    for n, (name, script, old, new, want, *more) in enumerate(MUTANTS):
        rc0, base = run(script, old, old + '\n', os.path.join(work, 'b%d' % n)) if n in (0, 3) else (None, None)
        if base is not None:
            clean = rc0 == 0 and all(a == 0 for a, _ in base.values())
            print('%s unchanged but for an empty line: exit %d, %d kinds, every kind accepts 0: %s' % (script, rc0, len(base), clean))
            ok = ok and clean
        rc, d = run(script, old, new, os.path.join(work, 'm%d' % n), more)
        got = {k for k, (a, _) in d.items() if a > 0}
        full = all(d[k][0] == d[k][1] for k in want)
        print('%s: the script exits %d; kinds that accept a run: %s' % (name, rc, '; '.join('%s %d of %d' % (k, d[k][0], d[k][1]) for k in d if d[k][0] > 0) or 'none'))
        good = rc == 1 and got == want and full
        print('    as expected (exactly %d kind(s), each accepting every run): %s' % (len(want), good))
        ok = ok and good
    print('DATA-CONTROLS-MUTANTS-END', 'ok' if ok else 'NOT AS EXPECTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
