#!/usr/bin/env python3
"""Mutants of sha_census.py (STATUS row 955): each replaces one exact-once span in a copy of the tool and runs its --selftest
there; a mutant is KILLED when the selftest fails, and the arms that fail must be the pinned ones. Row 956 moved M3's span
(the loop now names the unit's tokens once) and M10's (CHECK is demoted too), and widened M1's pin by the two new arms that
carry a mark (A15, K3); mutants_956.py runs these ten and two more. Row 957 widened M1's pin by A17-A19 and R1 and M8's by
A18-A19 (the new arms carry a mark, and R1 needs a CHECK row); mutants_957.py runs all of them. Row 958 widened M1's pin
by A20 (its two rows read PRIVATE with no mark); mutants_958.py runs all of them and one more. Row 959 widened M1's pin by
A21 (the same); mutants_959.py runs all of them and one more. Row 962 widened M1's pin by A22 (the same); mutants_962.py
runs all of them and two more. Row 964 widened M1's pin by A23 (`local <sha>` is no mark then, and where it decides the
sweep reads MARKED for CHECK; `LOCAL` still is one) and M8's by A23
(the sweep's `local <sha>` units lose their mark before); mutants_964.py runs all of them and six more.
Row 966 widened M1's and M8's pins by A27 (its marks are `local <sha>`) and M6's by A24 (a mark one character past the
window is found); mutants_966.py runs all of them and eleven more than mutants_964.py."""
import os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(HERE, 'sha_census.py')
MUTANTS = [
    ('M1-no-mark', "MARK = re.compile(r'(?i:no public", "MARK = re.compile(r'(?!)(?i:no public",
     {'A3-marked.md', 'A4-wrapped.md', 'A12-local.md', 'A13-on-no-ref.md', 'A14-hash-near-mark.md',
      'A15-shared-mark.md', 'K3-check-unlabelled', 'A17-two-marks.md', 'A18-local-after.md', 'A19-local-before.md',
      'R1-run-check-unlabelled', 'A20-tie.md', 'A21-tie-reverse.md', 'A22-near-tie.md', 'A23-sweep',
      'A27-holding-mark'}),
    ('M2-no-join', "        if line.lstrip().startswith('|') or not line.strip():",
     "        if True:", {'A4-wrapped.md'}),
    ('M3-no-digits', "for m in toks + list(DIGITS.finditer(unit)):", "for m in toks:", {'A11-digits.md'}),
    ('M4-no-maps', "[f for f in names if f.endswith('SHA-MAP.tsv')]", "[]", {'A2-mapped.md'}),
    ('M5-first-line', "        if o <= off:\n            ln = l", "        if False:\n            ln = l", {'A5-line'}),
    ('M6-wide-window', "MARKWIN = (80, 200)", "MARKWIN = (80, 100000)", {'A9-far-mark.md', 'A24-window-edges'}),
    ('M7-table-joined', "        if line.lstrip().startswith('|') or not line.strip():",
     "        if not line.strip():", {'A10-table.md'}),
    ('M8-no-local-prefix', r"|\blocal `?[0-9a-f]{7,40})", ")",
     {'A12-local.md', 'A18-local-after.md', 'A19-local-before.md', 'A23-sweep', 'A27-holding-mark'}),
    ('M9-no-on-no-ref', "resolves? nowhere|on no ref|", "resolves? nowhere|", {'A13-on-no-ref.md'}),
    ('M10-mark-not-demoted', "        if r[0] in ('MARKED', 'CHECK') and private and r[3] not in where:",
     "        if False:", {'A14-hash-near-mark.md'}),
]


def main(mutants=MUTANTS):
    src = open(TOOL, encoding='utf-8').read()
    killed = asp = 0
    for name, old, new, pinned in mutants:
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
    print(f'MUTANTS run={len(mutants)} killed={killed} as-pinned={asp}')
    return 0 if killed == asp == len(mutants) else 1


if __name__ == '__main__':
    sys.exit(main())
