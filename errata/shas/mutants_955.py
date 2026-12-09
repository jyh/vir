#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 955): each replaces one exact-once span in a copy of the tool and runs its --selftest
there; a mutant is KILLED when the selftest fails, and the arms that fail must be the pinned ones."""
import os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(HERE, 'sha_census.py')
MUTANTS = [
    ('M1-no-mark', "MARK = re.compile(r'(?i:no public", "MARK = re.compile(r'(?!)(?i:no public",
     {'A3-marked.md', 'A4-wrapped.md', 'A12-local.md', 'A13-on-no-ref.md', 'A14-hash-near-mark.md'}),
    ('M2-no-join', "        if line.lstrip().startswith('|') or not line.strip():",
     "        if True:", {'A4-wrapped.md'}),
    ('M3-no-digits', "for m in list(TOK.finditer(unit)) + list(DIGITS.finditer(unit)):",
     "for m in list(TOK.finditer(unit)):", {'A11-digits.md'}),
    ('M4-no-maps', "[f for f in names if f.endswith('SHA-MAP.tsv')]", "[]", {'A2-mapped.md'}),
    ('M5-first-line', "        if o <= off:\n            ln = l", "        if False:\n            ln = l", {'A5-line'}),
    ('M6-wide-window', "MARKWIN = (80, 200)", "MARKWIN = (80, 100000)", {'A9-far-mark.md'}),
    ('M7-table-joined', "        if line.lstrip().startswith('|') or not line.strip():",
     "        if not line.strip():", {'A10-table.md'}),
    ('M8-no-local-prefix', r"|\blocal `?[0-9a-f]{7,40})", ")", {'A12-local.md'}),
    ('M9-no-on-no-ref', "resolves? nowhere|on no ref|", "resolves? nowhere|", {'A13-on-no-ref.md'}),
    ('M10-mark-not-demoted', "        if r[0] == 'MARKED' and private and r[3] not in where:",
     "        if False:", {'A14-hash-near-mark.md'}),
]


def main():
    src = open(TOOL, encoding='utf-8').read()
    killed = asp = 0
    for name, old, new, pinned in MUTANTS:
        n = src.count(old)
        if n != 1:
            print(f'MUTANT {name}\tVOID: the span occurs {n} times')
            continue
        with tempfile.TemporaryDirectory() as tmp:
            p = os.path.join(tmp, 'sha_census.py')
            open(p, 'w', encoding='utf-8').write(src.replace(old, new))
            r = subprocess.run([sys.executable, p, '--selftest'], capture_output=True, text=True)
        failed = set(re.findall(r'^ARM (\S+)\t.*\tFAIL$', r.stdout, re.M))
        k = r.returncode != 0
        killed += k
        same = failed == pinned
        asp += same
        print(f'MUTANT {name}\trc={r.returncode}\tfailed={sorted(failed)}\tpinned={sorted(pinned)}\t'
              f'{"KILLED" if k else "SURVIVED"}\t{"AS PINNED" if same else "NOT AS PINNED"}')
    print(f'MUTANTS run={len(MUTANTS)} killed={killed} as-pinned={asp}')
    return 0 if killed == asp == len(MUTANTS) else 1


if __name__ == '__main__':
    sys.exit(main())
