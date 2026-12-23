#!/usr/bin/env python3
"""mk_headlines_steps.py [--check | --selftest]: write HEADLINES-BROWNFIELD-STEPS.tsv, the list of step-count theorems (rows 992 to 1034): every column-0
theorem in Brownfield/S2B/*.lean, control files (*Ctl*) and closed calls (Closed*) apart, whose statement bounds the number of machine steps, `∃ … mm, mm ≤ BOUND ∧ …`. A statement
runs from the name to the first `:=` outside brackets. The bound is read from it, whitespace flattened; nothing is typed. REFUSED, with no file written: a theorem
named `*_x86*_steps` or `*_steps_z` with no such bound; and a count of rows that differs from the count of `∃ … mm, mm ≤` in the files, taken
separately (a bound that belongs to no theorem's own statement). Limits: a bound in another shape in a theorem with another
name is not seen, and files outside S2B are not read (crc32_x86_in, Brownfield/WrapIn.lean, has one). With --check: exit 1 if the file on disk is not what this would write.
Run from brownfield/."""
import glob, re, sys

BOUND = r'∃ [^,]*\bmm, mm ≤ (.*?) ∧ '


def statement(t, i):
    """t[i:] up to the first `:=` at bracket depth 0, or to the next column-0 theorem"""
    depth = 0
    for j in range(i, len(t)):
        c = t[j]
        if c in '([{⟨':
            depth += 1
        elif c in ')]}⟩':
            depth -= 1
        elif depth == 0 and t.startswith(':=', j) or t.startswith('\ntheorem ', j):
            return t[i:j]
    return t[i:]


def wanted(f):
    """a file of theorems for all arguments: no control file, no file of closed calls"""
    b = f.split('/')[-1]
    return 'Ctl' not in b and not b.startswith('Closed')


def read(files):
    rows, odd, seen = [], [], 0
    for f, t in files:
        seen += len(re.findall(r'∃ [^,∃]*\bmm, mm ≤ ', ' '.join(t.split())))
        for m in re.finditer(r'^theorem (\w+)', t, re.M):
            s = ' '.join(statement(t, m.end()).split())
            b = re.search(BOUND, s)
            where = f'{f}:{t[:m.start()].count(chr(10)) + 1}'
            if b:
                rows.append((m[1], f'brownfield/{where}', b[1]))
            elif re.search(r'_x86\w*_steps(_z)?$', m[1]):
                odd.append(f'{where} {m[1]}')
    if odd:
        return rows, f'a step theorem in another form: {odd}'
    if seen != len(rows):
        return rows, f'{seen} bounds in the files, {len(rows)} in theorems\' statements'
    return rows, '' if rows else 'no step theorem'


def selftest():
    good = 'theorem a_x86_steps (n : Nat) (c : C := d) : ∃ s mm, mm ≤ 3 + 2 * n ∧ P := by\n  x\n'
    term = 'theorem a_x86_steps (n : Nat) : Q n := f n\n\ntheorem b_x86_steps : ∃ s mm, mm ≤ 9 ∧ P := by\n  x\n'
    inner = good + 'theorem c : R := by\n  have : ∃ s mm, mm ≤ 7 ∧ P := z\n'
    r1, e1 = read([('g.lean', good)])
    _, e2 = read([('t.lean', term)])
    _, e3 = read([('i.lean', inner)])
    pick = [f for f in ('d/X86ClosedSteps.lean', 'd/ClosedUjStepsZ2.lean', 'd/X86UjStepsCtl.lean', 'd/X86UjSteps.lean') if wanted(f)]
    ok = pick == ['d/X86ClosedSteps.lean', 'd/X86UjSteps.lean'] and e1 == '' and r1 == [('a_x86_steps', 'brownfield/g.lean:1', '3 + 2 * n')] and 'another form' in e2 and '2 bounds' in e3
    print('mk_headlines_steps --selftest: a good theorem read; one with no bound before one with, and a bound inside a proof, refused; control files and closed calls left out:', 'ok' if ok else 'NOT ok')
    return 0 if ok else 1


def main():
    if sys.argv[1:] == ['--selftest']:
        return selftest()
    files = [(f, open(f, encoding='utf-8').read()) for f in sorted(glob.glob('Brownfield/S2B/*.lean')) if wanted(f)]
    rows, why = read(files)
    if why:
        print('REFUSED:', why)
        return 1
    out = ('# the step-count theorems of the x86 programs (rows 992 to 1034): how many machine steps a compiled call takes, at most '
           '(tools/mk_headlines_steps.py)\nlayer\tname\tdecl\tsearch\tbound\n'
           + ''.join(f'brownfield\t{n}\t{d}\tbrownfield\t{b}\n' for n, d, b in rows))
    P = 'HEADLINES-BROWNFIELD-STEPS.tsv'
    if sys.argv[1:] == ['--check']:
        same = open(P, encoding='utf-8').read() == out
        print(f'{P}: {len(rows)} rows,', 'as written' if same else 'DIFFERS from what the sources give')
        return 0 if same else 1
    open(P, 'w', encoding='utf-8').write(out)
    print(f'{P}: {len(rows)} rows, from {len(files)} files')
    return 0


sys.exit(main())
