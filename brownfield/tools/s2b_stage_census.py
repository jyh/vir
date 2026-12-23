#!/usr/bin/env python3
"""s2b_stage_census.py — STATUS-vir row 608 (SURVEY-S2B-FIFTH Addendum 2): the six programs' S2B chains, runs per stage, by script.

usage: python3 -I tools/s2b_stage_census.py [--rules]      (any cwd; reads logs/bf-*.log beside this file)

Each log's first line names its target(s) (`targets=`, a build) or its file (`file=`, an audit); its last `saltbuild EXIT=N` line is
its verdict (NONE if the run never finished). A log is classified by NAME, by the rules below, which this tool prints with --rules
and which are the whole of its judgement:
- PROGRAM by the first matching token, in this order: m2 (UnescM2|Mv), sum_copy (SumCopy|Sf), adler (Adler|Av), p1 (UnescD6P1|
  UnescP1|Up at a name's end or before Mut; row 705, sudo 1.9.5p1, BEFORE D6 because its names contain UnescD6), D6 (UnescD6|Uv),
  strlcpy (Strlcpy|Sv), then row 722's c-ares functions BEFORE crc32 (whose `Cv` and `^SrcTyped` caught them until the 171st
  head): cares_sz (CaresSize|Zv, cares_size_fixed), cares_cnt (CaresCount|Kv, cares_count), cares_fix (CaresEncodeFixed|
  CaresFixed|Fv, cares_encode_fixed), cares_enc (CaresEnc|Ev, cares_encode, after cares_fix, which claims the 1.12.0 names
  first), each suffix at a name's end or before Mut/Probe; crc32 (Crc32|Cv, and crc32's unsuffixed
  SrcTyped/SrcTransfer/SrcR); INFRA for program-independent files.
  Item5X86 (row 705's x86 corollary) is stage 4.
- STAGE: m2's value stages first (M2V → V-L2, M2CvV → V-0b, TransferMvV → V-2, X86MvV → V-4); then CvProbe/FcvProbe → 0a;
  Green or <prog>CvMut → 0b; Typed (not SrcTyped) → 1; Statics/Env/Transfer (not SrcTransfer) → 2; Src → 3; Inst/X86 → 4;
  Refute → refute; AllocLink → extra. A multi-target build takes its HIGHEST stage.
- KIND: an audit whose name holds `Mut` is a RED; any other audit is a MEASUREMENT; a build is a PROOF build.
- OVERRIDES (each with its source): see OVERRIDES below.
- NO RUN: a log with no `saltbuild EXIT=` line (a withdrawn or killed ticket) is listed with an `x` and counted in no column.
A name no rule places is printed UNCLASSIFIED, never guessed. Only bf-196 onward is read: the S2B chains begin at crc32's (row 564).
"""
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(HERE, '..', 'logs')
FIRST = 196

INFRA = {'Sim2B', 'TypingBCheck', 'NoOvfSrcB', 'ThinCensus', 'ThinProbe', 'ThinClash', 'S3TProbe', 'RepointProbe',
         'S3TProbeIdx', 'X86Gen', 'X86GenCS', 'StmtIdChecks', 'StmtIdReds'}
OVERRIDES = {
    'X86Crc32Probe': ('INFRA', '-', 'RESULTS-T-CAPVAR (T\'s --cap-var mode, before any chain)'),
    'X86Crc32CvProbe': ('INFRA', '-', 'RESULTS-T-CAPVAR'),
    'SumCopyB4Probe': ('sum_copy', '0b', 'RESULTS-SUMCOPY-CV (a measurement of the port\'s block 4)'),
    'GreenUnescD6P1V': ('p1', 'extra', 'RESULTS-SUDO-ITEM5-LEAN (row 704\'s L2 value file, not a port; PRICE-SUDO-ITEM5-X86 named the label)'),
    'GreenCaresSizeV': ('cares_sz', 'extra', 'RESULTS-CARES-SIZE-VALUE (row 709\'s L2 value file, before the chain; not a port)'),
    'GreenCaresCountV': ('cares_cnt', 'extra', 'RESULTS-CARES-COUNT-VALUE (row 709\'s L2 value file, before the chain; not a port)'),
    'AdlerMcHb': ('adler', '0b', 'SURVEY-ADLER-X86 / RESULTS-ADLER-CV (profiles before the port)'),
    'AdlerMcHb2': ('adler', '0b', 'the same'),
    'AdlerMcHb3': ('adler', '0b', 'the same'),
    'AdlerCvHb': ('adler', '0b', 'the same'),
}
PROGS = [('m2', r'UnescM2|Mv'), ('sum_copy', r'SumCopy|Sf'), ('adler', r'Adler|Av'), ('p1', r'UnescD6P1|UnescP1|Up$|UpMut'), ('D6', r'UnescD6|Uv'),
         ('strlcpy', r'Strlcpy|Sv'),
         ('cares_sz', r'CaresSize|Zv$|ZvMut'), ('cares_cnt', r'CaresCount|Kv$|KvMut'),
         ('cares_fix', r'CaresEncodeFixed|CaresFixed|Fv$|FvMut|FvProbe'), ('cares_enc', r'CaresEnc|Ev$|EvMut'),
         ('crc32', r'Crc32|Cv|^SrcTyped|^SrcTransfer|^SrcR$')]
ORDER = ['0a', '0b', '1', '2', '3', '4', 'V-L2', 'V-0b', 'V-2', 'V-4', 'refute', 'extra']
PORDER = ['crc32', 'strlcpy', 'D6', 'adler', 'sum_copy', 'm2', 'p1', 'cares_sz', 'cares_cnt', 'cares_fix', 'cares_enc']
SRANK = {s: i for i, s in enumerate(ORDER)}


def base(n):
    n = n.strip()
    for p in ('Brownfield.S2B.', 'Brownfield.', 'attempts/'):
        if n.startswith(p):
            n = n[len(p):]
    return n[:-5] if n.endswith('.lean') else n


def prog_of(b):
    if b in INFRA:
        return 'INFRA'
    for p, rx in PROGS:
        if re.search(rx, b):
            return p
    return None


def stage_of(b):
    rules = [(r'M2CvV', 'V-0b'), (r'M2V', 'V-L2'), (r'TransferMvV', 'V-2'), (r'X86MvV', 'V-4'),
             (r'CvProbe|FcvProbe', '0a'), (r'^Green|^(Crc32|Strlcpy|UnescD6|Adler|UnescP1|CaresSize|CaresCount|CaresFixed|CaresEnc)CvMut', '0b'),
             (r'^Refute', 'refute'),
             (r'^AllocLink', 'extra'), (r'^Typed', '1'), (r'^(Statics|Env|Transfer)', '2'), (r'^(Adler)?Src', '3'),
             (r'^(Inst|X86|Item5X86)', '4')]
    for rx, s in rules:
        if re.search(rx, b):
            return s
    return None


def logs():
    out = []
    for p in glob.glob(os.path.join(LOGS, 'bf-*.log')):
        m = re.match(r'bf-(\d+)\.log$', os.path.basename(p))
        if not m or int(m.group(1)) < FIRST:
            continue
        raw = open(p, 'rb').read().decode('utf-8', 'replace')
        first = raw.split('\n', 1)[0]
        mode = re.search(r'mode=(\S+)', first)
        tg = re.search(r'targets=(\S+)', first)
        fl = re.search(r'file=(\S+)', first)
        names = tg.group(1).split(',') if tg else ([fl.group(1)] if fl else [])
        ex = re.findall(r'saltbuild EXIT=(\d+)', raw)
        out.append((int(m.group(1)), mode.group(1) if mode else '?', names, ex[-1] if ex else 'NONE'))
    return sorted(out)


def classify(names, mode):
    bs = [base(n) for n in names]
    if not bs:
        return None, None, None, 'no target in the header'
    for b in bs:
        if b in OVERRIDES:
            p, s, why = OVERRIDES[b]
            kind = 'red' if (mode == 'audit' and 'Mut' in b) else ('measure' if mode == 'audit' else 'proof')
            return p, s, kind, 'override: ' + why
    progs = {prog_of(b) for b in bs}
    if None in progs or len(progs) != 1:
        return None, None, None, 'program %s' % sorted(str(x) for x in progs)
    p = progs.pop()
    if p == 'INFRA':
        return 'INFRA', '-', 'measure' if mode == 'audit' else 'proof', 'infra'
    ss = [stage_of(b) for b in bs]
    if None in ss:
        return None, None, None, 'stage of %s' % [b for b, s in zip(bs, ss) if s is None]
    s = max(ss, key=lambda x: SRANK[x])
    kind = 'red' if (mode == 'audit' and any('Mut' in b for b in bs)) else ('measure' if mode == 'audit' else 'proof')
    return p, s, kind, 'rules'


def main():
    if '--rules' in sys.argv:
        print(__doc__)
        for k, v in OVERRIDES.items():
            print('OVERRIDE %-16s -> %s %s  (%s)' % (k, v[0], v[1], v[2]))
        return 0
    cells, unc, infra = {}, [], []
    rows = logs()
    for n, mode, names, ex in rows:
        p, s, kind, why = classify(names, mode)
        if ex == 'NONE' and p is not None:
            kind = 'none'
        if p is None:
            unc.append((n, names, why))
            continue
        if p == 'INFRA':
            infra.append((n, ex))
            continue
        cells.setdefault((p, s), []).append((n, kind, ex))
    print('POPULATION bf-%d..bf-%d: %d logs; INFRA %d; UNCLASSIFIED %d' % (rows[0][0], rows[-1][0], len(rows), len(infra), len(unc)))
    print('%-9s %-6s %5s %5s %6s %4s %5s  %s' % ('program', 'stage', 'proof', 'green', '1st=0', 'red', 'meas', 'logs'))
    tot = {}
    for p in PORDER:
        for s in ORDER:
            c = cells.get((p, s))
            if not c:
                continue
            pr = [x for x in c if x[1] == 'proof']
            first = pr[0][2] if pr else '-'
            print('%-9s %-6s %5d %5d %6s %4d %5d  %s' % (
                p, s, len(pr), sum(1 for x in pr if x[2] == '0'), 'Y' if first == '0' else ('N' if pr else '-'),
                sum(1 for x in c if x[1] == 'red'), sum(1 for x in c if x[1] == 'measure'),
                ' '.join('%d%s' % (x[0], {'proof': '', 'red': 'r', 'measure': 'm', 'none': 'x'}[x[1]]) for x in c)))
            tot[p] = tot.get(p, 0) + sum(1 for x in c if x[1] != 'none')
    print('TOTAL per program (logs classified to it): ' + ' '.join('%s %d' % (p, tot.get(p, 0)) for p in PORDER))
    print('FIRST-BUILD GREEN per stage (programs with a proof build there):')
    for s in ORDER[:10]:
        ps = [p for p in PORDER if any(x[1] == 'proof' for x in cells.get((p, s), []))]
        if not ps:
            continue
        ys = [p for p in ps if [x for x in cells[(p, s)] if x[1] == 'proof'][0][2] == '0']
        print('  %-5s %d of %d  (Y: %s)' % (s, len(ys), len(ps), ' '.join(ys) or '-'))
    print('COSTLIEST STAGE per program (most logs; ties listed):')
    for p in PORDER:
        ss = {s: sum(1 for x in c if x[1] != 'none') for (q, s), c in cells.items() if q == p and s not in ('refute', 'extra')}
        if ss:
            mx = max(ss.values())
            print('  %-9s %s (%d logs)' % (p, ' '.join(s for s in ORDER if ss.get(s) == mx), mx))
    print('INFRA: ' + ' '.join('%d' % n for n, _ in infra))
    for n, names, why in unc:
        print('UNCLASSIFIED bf-%d %s (%s)' % (n, ','.join(names), why))
    return 0


if __name__ == '__main__':
    sys.exit(main())
