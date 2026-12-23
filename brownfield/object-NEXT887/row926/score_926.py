#!/usr/bin/env python3
"""score_926.py — STATUS-vir row 926: score PREDICTIONS-CHAIN-LOGS-926's CL1-CL13 from a run_926 output directory, the red
receipts in red/ and rows 924-925's stored outputs. CL9' and CL10' are the stored runs regenerating, read by their own diff -r
(RESULTS-CHAIN-LOGS-926). Every EXPECTED figure below is one the pin states (ac77e18a); none is read from the run.

Stage lines are read by chain_logs' fixed columns (`  %-40s %3d  %s`), never a regex split. RECORDED is the verdict set
RESULTS-CHAIN-LOGS-926 states: rc 0 iff the run reproduces it. plants_926.py calls verdicts() with a planted `read`.

usage (from brownfield/): python3 -I object-NEXT887/row926/score_926.py OUTDIR"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.dirname(HERE)
RED = os.path.join(HERE, 'red')
S924 = os.path.join(OBJ, 'row924')
S925 = os.path.join(OBJ, 'row925')

T27 = 'the block stepper (row 532)'
T28 = 'adler32_z at L2 (rows 530-536)'
T29 = 'strlcpy at L2 (rows 537-540)'
T30 = 'sudo unescape at L2: narrowed, D6 (rows 543-548)'
T31 = 'crc32_z at L2 (rows 555-561)'
NEW = (T27, T28, T29, T30, T31)
TAIL = {T27: '(6 numbers), 6 attributed, 0 UNCITED, 0 ABSENT', T28: '(39 numbers), 39 attributed, 0 UNCITED, 0 ABSENT',
        T29: '(16 numbers), 16 attributed, 0 UNCITED, 0 ABSENT', T30: '(32 numbers), 32 attributed, 0 UNCITED, 0 ABSENT',
        T31: '(18 numbers), 18 attributed, 0 UNCITED, 0 ABSENT'}
STAGES = {
    T27: [('stepper (row 532)', 6, '87..92')],
    T28: [('safety triple (row 530)', 12, '93..103, 105'), ('S1 (row 533)', 1, '104'), ('value 1, len 1 (row 534)', 5, '106..110'),
          ('value 2, len < 16 (row 534)', 4, '111..114'), ('value 3, the NMAX loops (row 534)', 3, '115..117'),
          ('value 4, the whole claim (row 534)', 5, '118..122'), ('value 5, the red (row 534)', 2, '123..124'),
          ('T --movechk, the port (row 536)', 7, '125..131')],
    T29: [('safety 1 (row 537)', 4, '132..135'), ('safety 2 (row 537)', 5, '136..140'), ('value V1 (row 540)', 2, '141..142'),
          ('value V2 (row 540)', 5, '143..147')],
    T30: [('fixed safety, stage 1 (row 543)', 5, '148..152'), ('m2 safety, stage 2 (row 543)', 3, '153..155'),
          ('the reds, stage 3 (row 543)', 2, '156..157'), ('fixed value V1 (row 546)', 4, '158..161'),
          ('fixed value V2 (row 546)', 4, '162..165'), ('D6 intake (row 548)', 0, ''), ('D6 safety (row 548)', 5, '166..170'),
          ('D6 value 1 (row 548)', 3, '171..173'), ('D6 value 2 (row 548)', 3, '174..176'), ('D6 reds (row 548)', 3, '177..179')],
    T31: [('safety (row 555)', 5, '180..184'), ('value (row 556)', 6, '185..190'), ('native check (row 560)', 0, ''),
          ('T global: the original (row 557)', 1, '191'), ('T --movechk-join (row 558)', 0, ''),
          ('the probed term (row 561)', 6, '192..197')]}
# CL7, each clause as the pin words it: (row, chain, stage indexes, test on their counts, the pin's words)
ROWS = [(532, T27, [0], lambda c: c == [6], '6'),
        (534, T28, [2, 3, 4, 5], lambda c: c == [5, 4, 3, 5] and sum(c) == 17, '17 = 5 + 4 + 3 + 5'),
        (536, T28, [7], lambda c: c == [7], '7'),
        (537, T29, [0, 1], lambda c: c[0] == 4 and sum(c) == 9, '4 and 9'),
        (540, T29, [2, 3], lambda c: sum(c) == 7, '7'),
        (543, T30, [0, 1, 2], lambda c: c == [5, 3, 2], '5, 3, 2'),
        (546, T30, [3, 4], lambda c: sum(c) == 8, '8'),
        (548, T30, [6, 7, 8, 9], lambda c: c == [5, 3, 3, 3], '5, 3, 3, 3'),
        (555, T31, [0], lambda c: c == [5], '5'), (556, T31, [1], lambda c: c == [6], '6'),
        (557, T31, [3], lambda c: c == [1], '1'), (561, T31, [5], lambda c: c == [6], '6')]
UNCOVERED = ('uncovered_924: 31 chains; logs 1062 (bf-1..bf-1066); in a declared span 902; in none 160: 1..50, 86, 304, '
             '346..399, 457..472, 652..659, 995..1020, 1063..1066')
RECORDED = {'CL1': 'FALSE', 'CL2': 'HOLDS', 'CL3': 'FALSE', 'CL4': 'HOLDS', 'CL5': 'HOLDS', 'CL6': 'HOLDS', 'CL7': 'FALSE',
            'CL8': 'HOLDS', 'CL9': 'FALSE', 'CL10': 'HOLDS', 'CL11': 'HOLDS', 'CL12': 'HOLDS', 'CL13': 'HOLDS'}


def default_read(p):
    return open(p, encoding='utf-8').read().splitlines()


def sections(lines):
    out = []
    for l in lines:
        if l.startswith('LIMITS'):
            break
        if l.startswith('== '):
            out.append((l, []))
        elif out:
            out[-1][1].append(l)
    return out


def stage_lines(body):
    lines = [l for l in body if not l.lstrip().startswith(('UNCITED', 'ABSENT', 'WIDE'))]
    got = [(l[2:42].rstrip(), int(l[43:46]), l[48:]) for l in lines
           if len(l) >= 46 and l[42] == ' ' and l[43:46].strip().isdigit() and (len(l) == 46 or l[46:48] == '  ')]
    return got if len(got) == len(lines) else None


def section_d(lines):
    i = [k for k, l in enumerate(lines) if l.startswith('## D.')]
    return lines[i[0]:] if len(i) == 1 else None


def verdicts(outdir, read=default_read, notes=None):
    notes = notes if notes is not None else []
    full = read(os.path.join(outdir, 'chain-logs-926.out'))
    secs = sections(full)
    sec = lambda t: [x for x in secs if x[0].startswith('== ' + t + ':')]
    got = {t: (stage_lines(sec(t)[0][1]) if len(sec(t)) == 1 else None) for t in NEW}
    v = {}
    new_bodies = [l for t in NEW for s in sec(t) for l in s[1]]
    owned = [l for l in full if 'OWNED BY' in l]
    notes.append('CL1: OWNED BY lines in the run %d, in chains 27-31 %d' % (len(owned), sum('OWNED BY' in l for l in new_bodies)))
    v['CL1'] = ('HOLDS' if not any(l.startswith('REFUSED') for l in full) and len(secs) == 31 and
                not any(l.lstrip().startswith('WIDE') for l in new_bodies) and not owned else 'FALSE')
    for k, t in (('CL2', T27), ('CL3', T28), ('CL4', T29), ('CL5', T30), ('CL6', T31)):
        s = sec(t)
        v[k] = 'HOLDS' if len(s) == 1 and s[0][0].endswith(TAIL[t]) and got[t] == STAGES[t] else 'FALSE'
        if v[k] == 'FALSE' and got[t]:
            notes.append('%s: %s' % (k, ' · '.join('%s %d (%s)' % (n, c, r) for (n, c, r), w in zip(got[t], STAGES[t])
                                                     if (n, c, r) != w)))
    # CL7: the rows' figures, each clause as pinned
    bad = []
    s28 = got[T28] or []
    if not (s28 and s28[0][2].endswith(', 105') and s28[0][1] - 1 == 11):
        bad.append('530: 11 = stage 1 less bf-105')
    for row, t, idx, test, words in ROWS:
        cs = [got[t][i][1] for i in idx] if got[t] and len(got[t]) > max(idx) else None
        if cs is None or not test(cs):
            bad.append('%d: %s read %s' % (row, words, cs))
    if bad:
        notes.append('CL7: ' + '; '.join(bad))
    v['CL7'] = 'HOLDS' if not bad else 'FALSE'
    cut = [i for i, l in enumerate(full) if l.startswith('== ' + T27)]
    lim = [i for i, l in enumerate(full) if l.startswith('LIMITS')]
    old = full[:cut[0]] + full[lim[0]:] if cut and lim else None
    v['CL8'] = 'HOLDS' if old == read(os.path.join(S924, 'chain-logs-924.out')) else 'FALSE'
    # CL9 as pinned: run_924 regenerates with chains 27-31 declared and its sources unchanged (the red receipt)
    v['CL9'] = 'HOLDS' if read(os.path.join(RED, 'uncovered-924.out')) == read(os.path.join(S924, 'uncovered-924.out')) \
        else 'FALSE'
    rc, sc = read(os.path.join(RED, 'census-925.out')), read(os.path.join(S925, 'census-925.out'))
    v['CL10'] = ('HOLDS' if rc and rc[0].startswith('forms_925: 31 chains,') and rc != sc and section_d(rc) is not None and
                 section_d(rc) == section_d(sc) else 'FALSE')
    v['CL11'] = 'HOLDS' if read(os.path.join(outdir, 'headline-rows.out')) == read(os.path.join(S924, 'headline-rows.out')) \
        else 'FALSE'
    v['CL12'] = 'HOLDS' if read(os.path.join(outdir, 'uncovered-926.out')) == [UNCOVERED] else 'FALSE'
    one = lambda f: read(os.path.join(outdir, f))
    v['CL13'] = 'HOLDS' if (one('chain-logs-selftest.out') == ['SELFTEST PASS: 5 of 5 arms'] and
                            one('headline-rows-selftest.out') == ['SELFTEST PASS: 3 of 3 arms'] and
                            one('forms-925-selftest.out') == ['SELFTEST PASS: 4 of 4 arms']) else 'FALSE'
    return v


def main(outdir):
    notes = []
    v = verdicts(outdir, notes=notes)
    for k in RECORDED:
        print('%-5s %s' % (k, v[k]))
    for n in notes:
        print('  note ' + n)
    held = sum(1 for k in RECORDED if v[k] == 'HOLDS')
    print('score_926: %d of %d scored predictions HOLD; not HOLDS: %s (CL9\' and CL10\' are read by the stored runs\' own '
          'diff -r)' % (held, len(RECORDED), ' '.join('%s %s' % (k, v[k]) for k in RECORDED if v[k] != 'HOLDS') or 'none'))
    same = all(v[k] == RECORDED[k] for k in RECORDED)
    print('score_926: the run %s the recorded verdicts' % ('REPRODUCES' if same else 'DOES NOT REPRODUCE'))
    return 0 if same else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: score_926.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
