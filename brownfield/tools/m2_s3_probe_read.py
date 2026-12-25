"""Read bf-1030's trace_state output (bare in an audit log, no info: header): the log is cut at each example's
`declaration uses sorry` warning, so the goals printed before warning k belong to example k. Per example: the number of goals
(⊢), whether each goal is a jump `SrcInRange (Tm.app DNV.M2.FatDnM2 ((Atom.const (Const.int N)).pair …` and its tag N; for
E13, the p value b13 WRITES (the one `Atom.prim L1.Prim.add [0, …]` atom per goal; a count unequal to the goals is printed as
READ FAILED). STATUS-vir row 874 (RESULTS-DN-M2-X86-S3P).
Usage: python3 -I tools/m2_s3_probe_read.py logs/bf-1030.log"""
import re
import sys

lines = open(sys.argv[1], encoding='utf-8', errors='replace').read().split('\n')
warn = [k for k, l in enumerate(lines) if re.match(r'attempts/DnM2X86S3Probe\.lean:\d+:0: warning: declaration uses', l)]
names = ['E0 (b0)', 'E11 (b11)', 'E13 (b13)', 'E18 (b18)', 'E19 (b19)']
if len(warn) != 5:
    sys.exit('expected 5 sorry warnings, found %d' % len(warn))
start = 0
# the first segment starts after the last import-build line before the first goal
for name, w in zip(names, warn):
    seg = lines[start:w]
    flat = ' '.join(' '.join(seg).split())
    goals = flat.count('⊢')
    tags = re.findall(r'⊢ SrcInRange \(Tm\.app DNV\.M2\.FatDnM2 \(\(Atom\.const \(Const\.int (\d+)\)\)\.pair', flat)
    print('%-10s goals %d   jump goals %d   tags %s' % (name, goals, len(tags), tags))
    if name.startswith('E13'):
        # the jump's state is the old tuple's projections (unnormalised); the slot b13 WRITES is the one prim atom in it
        found = 0
        for m in re.finditer(r'\(Atom\.prim L1\.Prim\.add \[Atom\.const \(Const\.int 0\), Atom\.const \(Const\.int (.*?)\)\]\)',
                             flat):
            found += 1
            print('   b13 → 26 writes p :=  0 + %s' % m.group(1))
        if found != goals:
            print('   READ FAILED: %d written-p atoms for %d goals' % (found, goals))
    if name.startswith('E11'):
        for m in re.finditer(r'⊢ SrcInRange \(Tm\.app DNV\.M2\.FatDnM2 \(\(Atom\.const \(Const\.int (1[23])\)\)\.pair', flat):
            print('   b11 case jumps to', m.group(1))
    start = w + 1
