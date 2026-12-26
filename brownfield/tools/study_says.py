#!/usr/bin/env python3
"""study_says.py: what the listed theorems say, by the shape of their statements (section 1 of the study's summary).

  python3 -I tools/study_says.py --layer DIR totals    the counts that the page quotes
  python3 -I tools/study_says.py --layer DIR rows      one row for each theorem (TSV on stdout)
  python3 -I tools/study_says.py --selftest

DIR is this folder in a full checkout. The theorems are those of study_cost.py (the three HEADLINES lists and its EXTRA) and, apart
from them, those of STUDY-OVERFLOW.tsv, which is read from beside this tool.

A statement is cut from its Lean file, from `theorem NAME` to the `:=` outside all brackets, and its conclusion is what follows the
first ` : ` outside all brackets. FIVE QUESTIONS are asked of it, each by a name of the layer's own definitions:
  run     does it begin with a run that ends in a value?  `Steps₂ ... (.ret`, in a premise or in the conclusion before a `→`
  room    does the conclusion allow a stop for lack of room?  `ResExit`
  ovf     does the conclusion allow a stop at an overflow?  `.ovf`
  steps   does the conclusion bound the machine's steps?  `mm ≤`
  cells   does the conclusion say what stands in memory?  `mem.readN` or `MemRel`
`stronger` is the theorem `NAME_reaches`, where there is one, whose statement has neither a run nor a stop for lack of room.
REFUSED: a theorem that is not declared exactly once; a statement with no conclusion, or whose conclusion does not speak of a state of
the x86 machine (`runP`); a run that stands in the conclusion and is no premise of it; a `NAME_reaches` that has a run or a stop.

WHAT IT DOES NOT SAY
 - What the value, the bound or the cells are, or that a premise can be met: it finds names, and reads no meaning.
 - `cells` is yes for one buffer and for all of them alike.
 - A premise under another name is not seen. (`dnM2_x86j_out_reaches` still asks that its reference function ends within a number of steps.)
"""
import glob, os, re, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import study_cost, study_overflow  # noqa: E402

ASKED = ('run', 'room', 'ovf', 'steps', 'cells')


def conclusion(s):
    depth = 0
    for i, c in enumerate(s):
        depth += (c in '([{⟨') - (c in ')]}⟩')
        if depth == 0 and s.startswith(' : ', i):
            return s[i + 3:]
    return ''


def after(s, i):
    """the text of s behind the term that begins at i: up to the end of its last bracketed argument on this level"""
    depth = 0
    while i < len(s):
        depth += (s[i] in '([{⟨') - (s[i] in ')]}⟩')
        if depth < 0:
            return ''
        if depth == 0 and s[i] in '→∧∨∃,':
            return s[i:]
        i += 1
    return ''


def ask(s):
    """(the five answers, the faults) of one statement"""
    c = conclusion(s)
    if not c:
        return None, ['no conclusion']
    bad = [] if 'runP' in c else ['the conclusion speaks of no state of the x86 machine']
    for m in re.finditer('Steps₂', c):
        if not after(c, m.start()).startswith('→'):
            bad.append('a run in the conclusion is no premise of it')
    runs = [m for m in re.finditer('Steps₂', s) if re.search(r'\(\.ret ', s[m.start():m.start() + 400])]
    return dict(run=bool(runs), room='ResExit' in c, ovf='.ovf' in c, steps='mm ≤' in c, cells='mem.readN' in c or 'MemRel' in c), bad


def declared(root):
    out = {}
    for p in glob.glob(os.path.join(root, 'Brownfield', '**', '*.lean'), recursive=True):
        text = study_overflow.slurp(p)
        for n in set(re.findall(r"^theorem ([\w']+)", text, re.M)):
            out.setdefault(n, []).append(text)
    return out


def names(root, over):
    listed = []
    for l in study_cost.LISTS:
        for r in study_overflow.slurp(os.path.join(root, l)).split('\n'):
            c = r.split('\t')
            if len(c) > 2 and not r.startswith('#') and c[0] != 'layer':
                listed.append(c[1])
    bad, table = study_overflow.rows(over)
    return listed + [e[1] for e in study_cost.EXTRA], [r['theorem'] for r in table], bad


def read(root, over):
    listed, other, bad = names(root, over)
    if not listed:
        bad.append('the lists name no theorem')
    where, rows = declared(root), []
    for part, ns in (('listed', listed), ('overflow', other)):
        for n in ns:
            st = [s for text in where.get(n, []) for s in study_overflow.statement(text, n)]
            if len(st) != 1:
                bad.append('%s: %d declarations' % (n, len(st)))
                continue
            got, why = ask(st[0])
            bad += ['%s: %s' % (n, w) for w in why]
            if got is None:
                continue
            twin = [s for text in where.get(n + '_reaches', []) for s in study_overflow.statement(text, n + '_reaches')]
            if len(twin) > 1:
                bad.append('%s_reaches: %d declarations' % (n, len(twin)))
            elif twin:
                t, why = ask(twin[0])
                if why or t['run'] or t['room']:
                    bad.append('%s_reaches is not stronger: %s' % (n, why or t))
            rows.append(dict(got, part=part, name=n, stronger=bool(twin), both=part == 'overflow' and n in listed))
    return bad, rows


def totals(rows):
    L = [r for r in rows if r['part'] == 'listed']
    O = [r for r in rows if r['part'] == 'overflow']
    n = lambda f, rs=L: sum(1 for r in rs if f(r))
    return '\n'.join([
        'listed theorems: %d' % len(L),
        'begin with a run that ends in a value: %d' % n(lambda r: r['run']),
        'allow a stop for lack of room: %d, of them without a run %d' % (n(lambda r: r['room']), n(lambda r: r['room'] and not r['run'])),
        'allow a stop at an overflow too: %d, of them without the stop for lack of room %d' % (n(lambda r: r['ovf']), n(lambda r: r['ovf'] and not r['room'])),
        'have neither a run nor a stop: %d, of them with a bound on the steps %d' % (n(lambda r: not (r['run'] or r['room'] or r['ovf'])), n(lambda r: r['steps'] and not (r['run'] or r['room'] or r['ovf']))),
        'have a run, no stop and a bound on the steps: %d' % n(lambda r: r['run'] and r['steps'] and not (r['room'] or r['ovf'])),
        'of those with a run and a stop, have a stronger form: %d' % n(lambda r: r['run'] and r['room'] and r['stronger']),
        'say what stands in memory: %d, nothing of memory %d' % (n(lambda r: r['cells']), n(lambda r: not r['cells'])),
        'theorems of STUDY-OVERFLOW.tsv: %d, among the listed %d, with a run or a stop for lack of room %d' % (len(O), n(lambda r: r['both'], O), n(lambda r: r['run'] or r['room'], O)),
    ]) + '\n'


def selftest():
    RUN = "∀ a σ', Steps₂ (e, σ) (.ret a, σ') → "
    END = 'R3 (.done ws) (runP p mm s)'
    ROOM = ' ∨ (∃ j, ResExit L (runP p mm s))'
    base = {'a_x86': '(h : 0 < n) : ' + RUN + '∃ mm, ' + END + ROOM, 'a_x86_reaches': '(h : 0 < n) : ∃ mm, ' + END,
            'b_x86': "(hs : Steps₂ (e, σ) (.ret a, σ')) : w = 1 ∧ ∃ mm, (" + END + ' ∨ W = .ovf)' + ROOM,
            'c_steps': ': ∃ mm, mm ≤ 3 + n ∧ ' + END + ' ∧ (runP p mm s).mem.readN q = 1', 'd_steps': ': ' + RUN + '∃ mm, mm ≤ 3 ∧ ' + END + ' ∧ MemRel m',
            study_cost.EXTRA[0][1]: ': ∃ mm, ' + END, 'o_pair': ': ' + END}
    right = 'listed theorems: 5\nbegin with a run that ends in a value: 3\nallow a stop for lack of room: 2, of them without a run 0\n' \
            'allow a stop at an overflow too: 1, of them without the stop for lack of room 0\nhave neither a run nor a stop: 2, of them with a bound on the steps 1\n' \
            'have a run, no stop and a bound on the steps: 1\nof those with a run and a stop, have a stronger form: 1\nsay what stands in memory: 2, nothing of memory 3\n' \
            'theorems of STUDY-OVERFLOW.tsv: 1, among the listed 0, with a run or a stop for lack of room 0\n'
    ch = lambda k, a, b: {k: base[k].replace(a, b)}
    # name, what changes in the statements, faults wanted, the lines of the totals that change (None: not asked)
    arms = [('as it is', {}, 0, []), ('the run is gone from the conclusion', ch('a_x86', RUN, ''), 0, [1, 2, 6]), ('the run is gone from the premises', ch('b_x86', 'Steps₂', 'Other'), 0, [1, 2]),
            ('the stop is gone', ch('a_x86', ROOM, ''), 0, [2, 6]), ('the stop stands in a premise only', {'a_x86': '(h : ResExit L s) : ' + RUN + '∃ mm, ' + END}, 0, [2, 6]),
            ('the overflow is gone', ch('b_x86', ' ∨ W = .ovf', ''), 0, [3]), ('the bound is gone', ch('c_steps', 'mm ≤ 3 + n ∧ ', ''), 0, [4]), ('the cells are gone', ch('d_steps', ' ∧ MemRel m', ''), 0, [7]),
            ('a run that proves nothing', ch('a_x86', '→ ∃ mm', '∧ ∃ mm'), 1, None), ('no x86 state', ch('c_steps', 'runP', 'runQ'), 1, None), ('no conclusion', {'c_steps': ''}, 1, None),
            ('the stronger form has a run', {'a_x86_reaches': base['a_x86']}, 1, None), ('the stronger form is gone', {'a_x86_reaches': None}, 0, [6]), ('a listed theorem is gone', {'b_x86': None}, 1, None),
            ('the theorem of the overflow has a stop', ch('o_pair', END, END + ROOM), 0, [8]), ('a theorem declared twice', {'b_x86': base['b_x86'] + ' := x\ntheorem b_x86 ' + base['b_x86']}, 1, None)]
    bad = 0
    for name, change, faults, lines in arms:
        with tempfile.TemporaryDirectory() as d:
            os.mkdir(os.path.join(d, 'Brownfield'))
            st = dict(base, **change)
            with open(os.path.join(d, 'Brownfield', 'A.lean'), 'w', encoding='utf-8') as h:
                h.write(''.join('theorem %s %s := by\n  simp\n' % (k, v) for k, v in st.items() if v is not None))
            for l, ns in zip(study_cost.LISTS, (['a_x86'], ['b_x86'], ['c_steps', 'd_steps'])):
                with open(os.path.join(d, l), 'w', encoding='utf-8') as h:
                    h.write('# c\nlayer\tname\tdecl\n' + ''.join('b\t%s\tA.lean:1\n' % n for n in ns))
            over = '\t'.join(study_overflow.COLS) + '\n' + '\t'.join(['p', 'on', 'one', 'o_pair', 'B.A', 'x', 'R.md', 's']) + '\n'
            got, rows = read(d, over)
        diff = [i for i, (x, y) in enumerate(zip(totals(rows).split('\n'), right.split('\n'))) if x != y]
        ok = len(got) == faults and (lines is None or diff == lines)
        bad += not ok
        print('%s %s: %d faults, lines %s%s' % ('ok ' if ok else 'BAD', name, len(got), diff, '' if ok else ', want %d and %s: %r' % (faults, lines, got)))
    print('selftest: %d arms, %d bad' % (len(arms), bad))
    return 1 if bad else 0


def main(a):
    if a == ['--selftest']:
        return selftest()
    if len(a) != 3 or a[0] != '--layer' or a[2] not in ('totals', 'rows'):
        print(__doc__.split('\n\n')[1])
        return 64
    bad, rows = read(a[1], study_overflow.slurp(os.path.join(os.path.dirname(HERE), 'STUDY-OVERFLOW.tsv')))
    if bad:
        print('\n'.join('REFUSED ' + b for b in bad))
        return 1
    if a[2] == 'totals':
        sys.stdout.write(totals(rows))
    else:
        print('\t'.join(('part', 'theorem') + ASKED + ('stronger',)))
        for r in rows:
            print('\t'.join([r['part'], r['name']] + ['yes' if r[k] else '-' for k in ASKED + ('stronger',)]))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
