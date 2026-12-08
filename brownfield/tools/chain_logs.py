#!/usr/bin/env python3
"""chain_logs.py — STATUS-vir row 916 (PRICE-CJSON PC8): the MEASURED logs of a proved chain, stage by stage, counted from the
RESULTS files that cite them. No Lean is run; nothing is typed but the chains below (stage name → its RESULTS files) and each
chain's SPAN (its first and last log), and the tool checks each span end against the citations of the stage that owns it.

usage: python3 -I tools/chain_logs.py [--selftest | --chains K]     (any cwd)
  --chains K reports the first K declared chains only (row 916's run uses 3), and since row 921 reads OWNED BY over those same
  K chains, so a stored run pinned at K reproduces what was declared when it was written (chains 15 and 16 lie inside c-ares
  whole's span; read over every chain, run_916 and run_918 would gain 20 OWNED BY lines: object-NEXT887/row921/red/).

THE RULE:
- A file CITES log N when its text names `bf-N`, or a range `bf-A..B`, `bf-A … bf-B`, `bf-A to bf-B`, `bf-A–B` (the forms in
  use; also `…`, `through`, and the second `bf-` optional) with A < B ≤ A + 60. A wider "range" is not a run (a census
  population or a typo): since row 924 it is read as its two ends only and printed `WIDE` in its chain's section (it refused
  the run until RESULTS-CARES-VERSIONS-X86 quoted the stage census's population bf-196..bf-456).
- A log's file is `logs/bf-%03d.log` (row 924): bf-001..bf-099 are stored zero-padded; until row 924 the tool opened `bf-%d.log`,
  so every number under 100 read ABSENT.
- A log in the chain's SPAN [first, last] belongs to the EARLIEST stage (in the chain's order) whose files cite it: a later
  file citing it is context. A log in the span cited by no file of the chain is UNCITED, printed with the module its header
  built (logged-build's `file=` or `targets=`), and counted in no stage. A NUMBER in the span with no file in logs/ is ABSENT
  (never run: RESULTS-CARES-WHOLE-S3C-2B says "bf-741 was never run"), printed with whether a chain file cites it, and counted
  in no stage, cited or not.
- SPAN CHECK: the first stage's files cite `first`, and the last stage's files cite `last`; otherwise refused.
- OWNERSHIP (row 918): an UNCITED log that another declared chain attributes to one of its stages is printed `OWNED BY` that
  chain and stage (chains run side by side interleave: c-ares A1 and sudo B1). It is still counted in no stage of this chain.
LIMITS (printed): a citation is not a provenance record; a log both stages needed is counted once, at the earlier; the spans
are declared (their ends checked, not derived); a log's cost in hours or heartbeats is not read.
--selftest: L1 v1.1.2's x86 stages read S12 3 · S3 8 · X1/X2 5 · M C B R G 13 · main 3 (32), PRICE-MUSL-M2-X86's figures, written
by the 233rd head by hand; L2 each range form in use reads its whole range (one fixture per form), and (row 924) a range wider
than 60 reads its two ends and is reported, not refused; L3 a cited number with no log is ABSENT and counted in no stage, and
(row 924) every `bf-N.log` name in logs/ reads present, the zero-padded ones included; L4 a log cited at two stages is counted once, at the earlier; L5 (row 918) a log uncited in one
chain and cited by a second reads OWNED BY the second.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LOGS = os.path.join(ROOT, 'logs')

CHAINS = [
    ('musl v1.1.2 (dn_v2_j; rows 838-858)', (941, 994), [
        ('0A', ['RESULTS-DN-0A.md']),
        ('R: v1.1.1 refuted by a fault', ['RESULTS-DN-R.md']),
        ('H: v1.1.1 diverges', ['RESULTS-DN-H.md']),
        ('L2 S1', ['RESULTS-DN-S1A.md', 'RESULTS-DN-S1B.md']),
        ('L2 S2', ['RESULTS-DN-S2.md']),
        ('L2 S3', ['RESULTS-DN-S3.md']),
        ('L2 S4', ['RESULTS-DN-S4.md']),
        ('x86 S12', ['RESULTS-DN-S12.md']),
        ('x86 S3', ['RESULTS-DN-X86-S3P.md', 'RESULTS-DN-X86-S3B.md', 'RESULTS-DN-X86-S3D.md']),
        ('X1/X2', ['RESULTS-DN-X86-X12.md']),
        ('M C B R G', ['RESULTS-DN-X86-CODE.md', 'RESULTS-DN-X86-WIT.md', 'RESULTS-DN-X86-WITRUN.md', 'RESULTS-HEADLINE-DN-GROUND.md']),
        ('main', ['RESULTS-DN-X86-MAIN.md'])]),
    ('musl M2, the agent fix (dn_m2_j; rows 863-882)', (1021, 1062), [
        ('SPEC', ['RESULTS-MUSL-M2-SPEC.md']),
        ('L2 term + total', ['RESULTS-MUSL-M2-TERM.md']),
        ('L2 versions vs v1.1.1', ['RESULTS-MUSL-M2-VERSIONS.md']),
        ('x86 S12', ['RESULTS-DN-M2-S12.md']),
        ('x86 S3', ['RESULTS-DN-M2-X86-S3P.md', 'RESULTS-DN-M2-X86-S3B.md', 'RESULTS-DN-M2-X86-S3D.md']),
        ('X1/X2', ['RESULTS-DN-M2-X86-X12.md']),
        ('M C B R G', ['RESULTS-DN-M2-X86-CODE.md', 'RESULTS-DN-M2-X86-WIT.md', 'RESULTS-DN-M2-X86-WITRUN.md',
                       'RESULTS-HEADLINE-DN-M2-GROUND.md']),
        ('main', ['RESULTS-DN-M2-X86-MAIN.md']),
        ('versions vs v1.1.2 (L2, x86, witness)', ['RESULTS-MUSL-M2-VERSIONS-V112.md', 'RESULTS-DN-M2-VERSIONS-X86.md',
                                                   'RESULTS-DN-M2-VERSIONS-X86-WIT.md'])]),
    ('c-ares whole (cares_whole_j; rows 783-811)', (696, 873), [
        ('SPEC', ['RESULTS-CARES-WHOLE-SPEC.md']),
        ('0A', ['RESULTS-CARES-WHOLE-0A.md']),
        ('L2 S1', ['RESULTS-CARES-WHOLE-S1.md']),
        ('L2 S2', ['RESULTS-CARES-WHOLE-S2-1.md', 'RESULTS-CARES-WHOLE-S2-2.md']),
        ('L2 S3', ['RESULTS-CARES-WHOLE-S3A.md', 'RESULTS-CARES-WHOLE-S3B.md', 'RESULTS-CARES-WHOLE-S3C-1.md',
                   'RESULTS-CARES-WHOLE-S3C-2A.md', 'RESULTS-CARES-WHOLE-S3C-2B.md', 'RESULTS-CARES-WHOLE-S3C-2C.md',
                   'RESULTS-CARES-WHOLE-S3C-2D.md']),
        ('L2 S4', ['RESULTS-CARES-WHOLE-S4A.md', 'RESULTS-CARES-WHOLE-S4C-1.md', 'RESULTS-CARES-WHOLE-S4C-2.md']),
        ('x86 TOP', ['RESULTS-CARES-WHOLE-X86-TOP.md']),
        ('x86 S12', ['RESULTS-CARES-WHOLE-X86-S12.md']),
        ('x86 S3', ['RESULTS-CARES-WHOLE-X86-S3A.md', 'RESULTS-CARES-WHOLE-X86-S3S.md', 'RESULTS-CARES-WHOLE-X86-S3B.md',
                    'RESULTS-CARES-WHOLE-X86-S3C1.md', 'RESULTS-CARES-WHOLE-X86-S3C2A.md', 'RESULTS-CARES-WHOLE-X86-S3C2B.md',
                    'RESULTS-CARES-WHOLE-X86-S3C2B-ARMB.md', 'RESULTS-CARES-WHOLE-X86-S3D.md']),
        ('X1/X2', ['RESULTS-CARES-WHOLE-X86-X1.md', 'RESULTS-CARES-WHOLE-X86-X2.md']),
        ('size + witness', ['RESULTS-CARES-WHOLE-X86-SIZE.md', 'RESULTS-BYTES-BOUND.md', 'RESULTS-CARES-WHOLE-X86-WIT4.md',
                            'RESULTS-CARES-WHOLE-X86-WIT4-RUN.md', 'RESULTS-HEADLINE-WHOLE-GROUND.md']),
        ('main', ['RESULTS-CARES-WHOLE-X86-MAIN.md'])]),
    # row 918 (PREDICTIONS-CHAIN-LOGS-918): the chains row 918 names, each span as its closing STATUS row states it
    ('sudo trio hardened: D6, p1, versions, m2, grounded (row 745)', (580, 611), [
        ('D6 0: term, safety, value', ['RESULTS-HARDENED-UJ-0.md']),
        ('D6 1+2', ['RESULTS-HARDENED-UJ-1.md']),
        ('D6 3', ['RESULTS-HARDENED-UJ-2.md']),
        ('D6 4a: x86', ['RESULTS-HARDENED-UJ-3.md']),
        ('p1 0, 1+2 and 3, 4a', ['RESULTS-HARDENED-UPJ-0.md', 'RESULTS-HARDENED-UPJ-1.md', 'RESULTS-HARDENED-UPJ-2.md']),
        ('versions at x86', ['RESULTS-HARDENED-VUJ-1.md']),
        ('m2 0, 1+2 and 3, 4a', ['RESULTS-HARDENED-MJ-0.md', 'RESULTS-HARDENED-MJ-1.md', 'RESULTS-HARDENED-MJ-2.md']),
        ('grounded: witness, walk, main', ['RESULTS-HARDENED-WUJ-1.md'])]),
    ('strlcpy hardened (row 746)', (612, 622), [
        ('0: term, safety, value', ['RESULTS-HARDENED-LJ-0.md']),
        ('1+2 and 3', ['RESULTS-HARDENED-LJ-1.md']),
        ('4a: x86', ['RESULTS-HARDENED-LJ-2.md']),
        ('grounded', ['RESULTS-HARDENED-LJ-3.md'])]),
    ('adler hardened (row 748)', (623, 635), [
        ('0: term, safety, value', ['RESULTS-HARDENED-AJ-0.md']),
        ('1+2 and 3', ['RESULTS-HARDENED-AJ-1.md']),
        ('4a: x86', ['RESULTS-HARDENED-AJ-2.md']),
        ('grounded', ['RESULTS-HARDENED-AJ-3.md'])]),
    ('crc32 hardened (row 750)', (636, 649), [
        ('0: term, safety, value', ['RESULTS-HARDENED-CJ-0.md']),
        ('1+2 and 3', ['RESULTS-HARDENED-CJ-1.md']),
        ('4a: x86', ['RESULTS-HARDENED-CJ-2.md']),
        ('grounded', ['RESULTS-HARDENED-CJ-3.md'])]),
    ('c-ares A1, the agent-written fix (rows 762-773)', (660, 690), [
        ('L2 REL', ['RESULTS-CARES-A1-REL.md']),
        ('L2 COUNT', ['RESULTS-CARES-A1-COUNT.md']),
        ('L2 VERSIONS', ['RESULTS-CARES-A1-VERSIONS.md']),
        ('J: the hardened term', ['RESULTS-CARES-A1-J.md']),
        ('x86 X86J-1', ['RESULTS-CARES-A1-X86J-1.md']),
        ('x86 X86J-2', ['RESULTS-CARES-A1-X86J-2.md']),
        ('x86 X86J-3', ['RESULTS-CARES-A1-X86J-3.md'])]),
    ('sudo B1 (rows 766-774)', (667, 695), [
        ('VALUE', ['RESULTS-SUDO-B1-VALUE.md']),
        ('J: the hardened term', ['RESULTS-SUDO-B1-J.md']),
        ('x86 X86J-1', ['RESULTS-SUDO-B1-X86J-1.md']),
        ('x86 X86J-2', ['RESULTS-SUDO-B1-X86J-2.md']),
        ('x86 X86J-3', ['RESULTS-SUDO-B1-X86J-3.md'])]),
    ('sudo set_cmnd W twin (rows 819-831)', (884, 940), [
        ('0A', ['RESULTS-UNESC-W-0A.md']),
        ('R', ['RESULTS-UNESC-W-R.md']),
        ('L2 S1', ['RESULTS-UNESC-W-S1.md', 'RESULTS-UNESC-W-S1B.md']),
        ('L2 S2', ['RESULTS-UNESC-W-S2.md']),
        ('L2 S3', ['RESULTS-UNESC-W-S3A.md', 'RESULTS-UNESC-W-S3B1.md', 'RESULTS-UNESC-W-S3B2.md']),
        ('L2 S4', ['RESULTS-UNESC-W-S4.md']),
        ('x86 S12', ['RESULTS-UNESC-W-S12.md']),
        ('x86 S3', ['RESULTS-UNESC-W-X86-S3A.md', 'RESULTS-UNESC-W-X86-S3B0.md', 'RESULTS-UNESC-W-X86-S3B.md',
                    'RESULTS-UNESC-W-X86-S3D.md']),
        ('X1/X2', ['RESULTS-UNESC-W-X86-X12.md']),
        ('witness (M C B R G)', ['RESULTS-UNESC-W-X86-CODE.md', 'RESULTS-UNESC-W-X86-WIT4.md', 'RESULTS-UNESC-W-X86-WITRUN.md',
                                 'RESULTS-HEADLINE-UW-GROUND.md']),
        ('main', ['RESULTS-UNESC-W-X86-MAIN.md'])]),
    # row 920 part (a) (PREDICTIONS-CHAIN-LOGS-920): the hardened chains whose closing rows state a figure
    ('c-ares item 5 hardened (rows 734-740)', (473, 542), [
        ('size (row 734)', ['RESULTS-HARDENED-ZV-%d.md' % i for i in range(6)]),
        ('StepJ (row 736)', ['RESULTS-STEPJ.md']),
        ('count (row 735)', ['RESULTS-HARDENED-KJ-%d.md' % i for i in range(6)]),
        ('T move-form (row 737)', ['RESULTS-T-MOVEFORM.md']),
        ('fixed writer 1.12.0 (row 738)', ['RESULTS-HARDENED-FJ-%d.md' % i for i in range(7)]),
        ('writer 1.11.0 (row 738)', ['RESULTS-HARDENED-EJ-%d.md' % i for i in range(6)]),
        ('versions (row 739)', ['RESULTS-HARDENED-VJ-%d.md' % i for i in range(1, 5)]),
        ('grounded p1 (row 740)', ['RESULTS-HARDENED-GP-1.md'])]),
    ('sum_copy hardened (row 743)', (543, 552), [
        ('SJ-0, SJ-0b', ['RESULTS-HARDENED-SJ-0.md', 'RESULTS-HARDENED-SJ-0b.md']),
        ('SJ-1', ['RESULTS-HARDENED-SJ-1.md']),
        ('SJ-2, SJ-2b', ['RESULTS-HARDENED-SJ-2.md', 'RESULTS-HARDENED-SJ-2b.md']),
        ('SJ-3', ['RESULTS-HARDENED-SJ-3.md'])]),
    ('the plain headlines grounded (row 744)', (553, 579), [
        ('GS-1: sum_copy', ['RESULTS-HARDENED-GS-1.md']),
        ('GS-2, 2b: the S3.B compiler copies', ['RESULTS-HARDENED-GS-2.md', 'RESULTS-HARDENED-GS-2b.md']),
        ('GS-3, 4: strlcpy, adler, sudo', ['RESULTS-HARDENED-GS-3.md', 'RESULTS-HARDENED-GS-4.md']),
        ('GS-5..5d: crc32', ['RESULTS-HARDENED-GS-5.md', 'RESULTS-HARDENED-GS-5b.md', 'RESULTS-HARDENED-GS-5c.md',
                            'RESULTS-HARDENED-GS-5d.md'])]),
    ('hardened _of_gen twins (row 754)', (650, 651), [
        ('GJ-1', ['RESULTS-HARDENED-GJ-1.md'])]),
    # row 921 (PREDICTIONS-CHAIN-LOGS-921): G_mem, then the `_out` twins; both spans lie inside c-ares whole's
    ('G_mem, the generic memory composition (row 800)', (769, 770), [
        ('G_mem', ['RESULTS-COMPOSE-MEM-T.md'])]),
    ('hardened _out twins (rows 803-813)', (771, 883), [
        ('c-ares 1.11.0 writer (row 803)', ['RESULTS-READBACK-T.md']),
        ('c-ares 1.12.0 writer (row 804)', ['RESULTS-READBACK-T-2.md']),
        ('sudo p1 and B1 (row 804)', ['RESULTS-READBACK-T-3.md']),
        ('strlcpy and D6 (row 804)', ['RESULTS-READBACK-T-4.md']),
        ('the six grounded (row 810)', ['RESULTS-OUT-GROUND.md']),
        ('m2 (row 812)', ['RESULTS-READBACK-T-5.md']),
        ('sum_copy (row 813)', ['RESULTS-SUMCOPY-OUT.md'])]),
    # row 922 part (a) (PREDICTIONS-CHAIN-LOGS-922): the plain S2B chains of bf-255..345, in log order; X86Gen's span holds
    # adler's, adler's ends at bf-298 (its bf-304 lies past it), sum_copy's AllocLink stands before stage 3
    ('strlcpy plain S2B (row 585)', (255, 270),
     [(s, ['RESULTS-STRLCPY-%s.md' % f]) for s, f in (('0a', 'CV0'), ('0b', 'CV'), ('1', 'TYPED'), ('2', 'STATICS'),
                                                      ('3', 'SRC'), ('4', 'X86'))]),
    ('sudo D6 plain S2B (row 586)', (271, 280),
     [(s, ['RESULTS-SUDO-D6-%s.md' % f]) for s, f in (('0a', 'CV0'), ('0b', 'CV'), ('1', 'TYPED'), ('2', 'STATICS'),
                                                      ('3', 'SRC'), ('4', 'X86'))]),
    ('X86Gen: G and #stmt_id (row 583)', (281, 303), [
        ('step 1', ['RESULTS-X86-GEN.md']),
        ('step 1b', ['RESULTS-X86-GEN-2.md']),
        ('step 2', ['RESULTS-STMT-ID.md'])]),
    ('adler plain S2B (row 588)', (282, 298),
     [(s, ['RESULTS-ADLER-%s.md' % f]) for s, f in (('0a', 'CV0'), ('0b', 'CV'), ('1', 'TYPED'), ('2', 'STATICS'),
                                                    ('3', 'SRC'), ('4', 'X86'))]),
    ('sum_copy plain S2B (rows 593-599)', (305, 321), [
        ('0a', ['RESULTS-SUMCOPY-FCV0.md']),
        ('0b', ['RESULTS-SUMCOPY-CV.md']),
        ('1', ['RESULTS-SUMCOPY-TYPED.md']),
        ('2', ['RESULTS-SUMCOPY-STATICS.md']),
        ('AllocLink', ['RESULTS-ALLOC-LINK.md']),
        ('3', ['RESULTS-SUMCOPY-SRC.md']),
        ('4', ['RESULTS-SUMCOPY-X86.md'])]),
    ('m2 plain S2B, safety and value (rows 600-607)', (322, 345),
     [(s, ['RESULTS-M2-%s.md' % f]) for s, f in (('0a', 'CV0'), ('0b', 'CV'), ('1', 'TYPED'), ('2', 'STATICS'),
                                                 ('3', 'SRC'), ('4', 'X86'), ('value L2', 'VALUE-1'),
                                                 ('value 0b/2/4', 'VALUE-2'))]),
    # row 923 part (b1) (PREDICTIONS-CHAIN-LOGS-923): crc32's S2B chain with the S2B infrastructure in its span, stages in ROW
    # order, each stage's files by its row's words (not by name); bf-196/197 (row 561, L2) lie before the span
    ('crc32 S2B and its infrastructure (rows 562-580)', (198, 254), [
        ('PX: the x86 price (row 562)', ['PRICE-CRC32-X86.md']),
        ('census (row 563)', ['CENSUS-S2B.md']),
        ('T --cap-var (row 564)', ['RESULTS-T-CAPVAR.md']),
        ('CV safety (row 565)', ['RESULTS-CRC32-CV.md']),
        ('CV value (row 567)', ['RESULTS-CRC32-CV-VALUE.md']),
        ('TypingB probe (row 568)', ['RESULTS-S2B-PROBE.md']),
        ('the B chain (row 569)', ['RESULTS-S2B-CHAIN.md']),
        ('1: typed (row 570)', ['RESULTS-S2B-TYPED.md']),
        ('2: statics (row 571)', ['RESULTS-S2B-STATICS.md']),
        ('2: transfer (row 572)', ['RESULTS-S2B-TRANSFER.md']),
        ('env + generic stage 3 (row 573)', ['RESULTS-S2B-ENV.md', 'RESULTS-S2B-SRC-B.md']),
        ("srcInRange over eCv' (row 574)", ['RESULTS-S2B-SRC-A.md']),
        ('inst (row 575)', ['RESULTS-S2B-INST.md']),
        ('the thin B chain (row 578)', ['RESULTS-S2B-THIN.md']),
        ('compile_x86 (row 579)', ['RESULTS-S2B-X86.md']),
        ('repoint (row 580 a)', ['RESULTS-S2B-REPOINT.md']),
        ('crc32_x86 (row 580 b)', ['RESULTS-S2B-COMPOSE.md'])]),
    # row 924 (PREDICTIONS-CHAIN-LOGS-924): the three chains that build the 19 plain theorems row 923 left UNMEASURED, each
    # stage's files by its row's words; rows 519 and 523 build nothing and add no brownfield file
    ('the probes through the proved compiler (rows 517-527)', (51, 85), [
        ('stage A, u32_add typed (row 517)', ['RESULTS-TYPED-PROBE.md']),
        ('stage B, u32_add_x86_proved (row 517)', ['RESULTS-TYPED-PROBE-B.md']),
        ('land (row 518)', ['RESULTS-LAND.md']),
        ('the target-side price (row 520)', ['PRICE-TARGET-SIDE.md']),
        ('u32_add concrete, steps 1-4 (row 521)', ['RESULTS-TARGET-B%d.md' % i for i in range(1, 6)]),
        ('autoImplicit off (row 522)', ['RESULTS-AUTOIMPLICIT.md']),
        ('land concrete (row 524)', ['RESULTS-TARGET-LAND.md']),
        ('ilen survey (row 525)', ['SURVEY-ILEN.md']),
        ('land 1 && 1 (row 526)', ['RESULTS-TARGET-LAND11.md']),
        ('land every a b (row 527)', ['RESULTS-TARGET-LANDALL.md'])]),
    ('sudo p1 through the B chain (row 705)', (400, 411),
     [(s, ['RESULTS-SUDO-P1-%s.md' % f]) for s, f in (('0a', 'CV0'), ('0b', 'CV'), ('1', 'TYPED'), ('2', 'STATICS'),
                                                      ('3', 'SRC'), ('4', 'X86'), ('item 5 at x86', 'ITEM5-X86'))]),
    ('c-ares item 5 at x86 (row 722)', (412, 456),
     [('%s %s' % (fn, s), ['RESULTS-CARES-%s-%s.md' % (p, f)])
      for fn, p, fs in (('size', 'SIZE', ()), ('count', 'COUNT', ()), ('1.12.0 writer', 'ENCODE-FIXED', ()),
                        ('1.11.0 writer', 'ENCODE', (('tight', 'X86-TIGHT'),)))
      for s, f in (('0a', 'CV0'), ('0b', 'CV'), ('1', 'TYPED'), ('2', 'STATICS'), ('3', 'SRC'), ('4', 'X86')) + fs]
     + [('versions', ['RESULTS-CARES-VERSIONS-X86.md'])]),
    # row 926 (PREDICTIONS-CHAIN-LOGS-926): the L1/L2 stages bf-087..197, one chain per program in log order; stages in the
    # order of work, each stage's files by its row's words, a row's price note in the stage it prices; bf-086 (row 527's) is
    # in no span
    ('the block stepper (row 532)', (87, 92), [
        ('stepper (row 532)', ['RESULTS-STEPPER.md'])]),
    ('adler32_z at L2 (rows 530-536)', (93, 131), [
        ('safety triple (row 530)', ['PRICE-ADLER-TRIPLE.md', 'RESULTS-ADLER-TRIPLE.md']),
        ('S1 (row 533)', ['RESULTS-ADLER-S1.md']),
        ('value 1, len 1 (row 534)', ['PRICE-ADLER-VALUE.md', 'RESULTS-ADLER-VALUE-1.md']),
        ('value 2, len < 16 (row 534)', ['RESULTS-ADLER-VALUE-2.md']),
        ('value 3, the NMAX loops (row 534)', ['RESULTS-ADLER-VALUE-3.md']),
        ('value 4, the whole claim (row 534)', ['RESULTS-ADLER-VALUE-4.md']),
        ('value 5, the red (row 534)', ['RESULTS-ADLER-VALUE-5.md']),
        ('T --movechk, the port (row 536)', ['PRICE-T-MOVECHK.md', 'RESULTS-T-MOVECHK.md'])]),
    ('strlcpy at L2 (rows 537-540)', (132, 147), [
        ('safety 1 (row 537)', ['PRICE-STRLCPY-TRIPLE.md', 'RESULTS-STRLCPY-TRIPLE-1.md']),
        ('safety 2 (row 537)', ['RESULTS-STRLCPY-TRIPLE-2.md']),
        ('value V1 (row 540)', ['PRICE-STRLCPY-VALUE.md', 'RESULTS-STRLCPY-VALUE-1.md']),
        ('value V2 (row 540)', ['RESULTS-STRLCPY-VALUE-2.md'])]),
    ('sudo unescape at L2: narrowed, D6 (rows 543-548)', (148, 179), [
        ('fixed safety, stage 1 (row 543)', ['PRICE-SUDO-TRIPLE.md', 'RESULTS-SUDO-TRIPLE-1.md']),
        ('m2 safety, stage 2 (row 543)', ['RESULTS-SUDO-TRIPLE-2.md']),
        ('the reds, stage 3 (row 543)', ['RESULTS-SUDO-TRIPLE-3.md']),
        ('fixed value V1 (row 546)', ['PRICE-SUDO-VALUE.md', 'RESULTS-SUDO-VALUE-1.md']),
        ('fixed value V2 (row 546)', ['RESULTS-SUDO-VALUE-2.md']),
        ('D6 intake (row 548)', ['SURVEY-SUDO-D6.md', 'RESULTS-SUDO-D6-INTAKE.md']),
        ('D6 safety (row 548)', ['RESULTS-SUDO-D6-SAFE.md']),
        ('D6 value 1 (row 548)', ['RESULTS-SUDO-D6-VALUE-1.md']),
        ('D6 value 2 (row 548)', ['RESULTS-SUDO-D6-VALUE-2.md']),
        ('D6 reds (row 548)', ['RESULTS-SUDO-D6-REDS.md'])]),
    ('crc32_z at L2 (rows 555-561)', (180, 197), [
        ('safety (row 555)', ['RESULTS-CRC32-TRIPLE.md']),
        ('value (row 556)', ['RESULTS-CRC32-VALUE.md']),
        ('native check (row 560)', ['RESULTS-CRC32-NATIVE.md']),
        ('T global: the original (row 557)', ['RESULTS-T-GLOBAL.md']),
        ('T --movechk-join (row 558)', ['RESULTS-T-MOVECHK-DUP.md']),
        ('the probed term (row 561)', ['RESULTS-CRC32-MC.md'])]),
]

ONE = re.compile(r'bf-(\d+)')
RANGE = re.compile(r'bf-(\d+) ?(?:\.\.|…|–| to | through ) ?(?:bf-)?(\d+)')


class Refuse(Exception):
    pass


def cites(text, rng=RANGE, wide=None):
    """the logs `text` cites; a range wider than 60 adds nothing past its two ends (ONE reads them) and is appended to `wide`"""
    out = set(int(n) for n in ONE.findall(text))
    for a, b in rng.findall(text):
        a, b = int(a), int(b)
        if b <= a:
            continue   # `bf-1061-47`-like suffixes and back-references are not ranges
        if b > a + 60:
            if wide is not None:
                wide.append((a, b))
            continue   # a population or a typo, never a run (row 924)
        out.update(range(a, b + 1))
    return out


def log_path(n):
    return os.path.join(LOGS, 'bf-%03d.log' % n)


def exists(n):
    return os.path.exists(log_path(n))


def header_module(n):
    with open(log_path(n), encoding='utf-8', errors='replace') as f:
        h = f.readline()
    m = re.search(r'(?:file|targets)=(\S+)', h)
    return m.group(1) if m else '?'


def attribute(span, stages, read, rng=RANGE):
    """[(stage, [logs])], uncited, absent [(n, cited?)]; refuses on a span end its stage does not cite"""
    lo, hi = span
    cited = [(name, set().union(*[cites(read(f), rng) for f in files])) for name, files in stages]
    if lo not in cited[0][1]:
        raise Refuse('span start bf-%d is not cited by the first stage (%s)' % (lo, stages[0][0]))
    if hi not in cited[-1][1]:
        raise Refuse('span end bf-%d is not cited by the last stage (%s)' % (hi, stages[-1][0]))
    owned, uncited, absent = [(name, []) for name, _ in stages], [], []
    for n in range(lo, hi + 1):
        if not exists(n):
            absent.append((n, any(n in cs for _, cs in cited)))
            continue
        for i, (name, cs) in enumerate(cited):
            if n in cs:
                owned[i][1].append(n)
                break
        else:
            uncited.append(n)
    return owned, uncited, absent


def ownership(chains, read, rng=RANGE):
    """n -> [(chain title, stage)] for every log some declared chain attributes to a stage"""
    own = {}
    for title, span, stages in chains:
        owned, _, _ = attribute(span, stages, read, rng)
        for name, ns in owned:
            for n in ns:
                own.setdefault(n, []).append((title, name))
    return own


def read_file(f):
    return open(os.path.join(ROOT, f), encoding='utf-8').read()


def runs(ns):
    out, i = [], 0
    while i < len(ns):
        j = i
        while j + 1 < len(ns) and ns[j + 1] == ns[j] + 1:
            j += 1
        out.append('%d' % ns[i] if i == j else '%d..%d' % (ns[i], ns[j]))
        i = j + 1
    return ', '.join(out)


def report(k=None):
    own = ownership(CHAINS[:k], read_file)
    for title, span, stages in CHAINS[:k]:
        owned, uncited, absent = attribute(span, stages, read_file)
        total = sum(len(ns) for _, ns in owned)
        print('== %s: span bf-%d..bf-%d (%d numbers), %d attributed, %d UNCITED, %d ABSENT' % (
            title, span[0], span[1], span[1] - span[0] + 1, total, len(uncited), len(absent)))
        for name, ns in owned:
            print('  %-40s %3d  %s' % (name, len(ns), runs(ns)))
        for n in uncited:
            owners = '; '.join('%s / %s' % (t.split(' (')[0], s) for t, s in own.get(n, []) if t != title)
            print('  UNCITED bf-%d  %s%s' % (n, header_module(n), ('  OWNED BY ' + owners) if owners else ''))
        for n, c in absent:
            print('  ABSENT  bf-%d  (no log; %s)' % (n, 'cited by a chain file' if c else 'cited by no chain file'))
        for f in sorted(set(f for _, files in stages for f in files)):
            wide = []
            cites(read_file(f), wide=wide)
            for a, b in wide:
                print('  WIDE    bf-%d..%d in %s (read as its two ends; a population or a typo, never a run)' % (a, b, f))
    print('LIMITS: a citation is not a provenance record; a log two stages cite is counted once, at the earlier; spans are')
    print('  declared (ends checked against their stages\' citations); UNCITED logs and ABSENT numbers are counted in no stage;')
    print('  no cost per log is read.')


def selftest():
    fails = []
    title, span, stages = CHAINS[0]
    owned, _, _ = attribute(span, stages, read_file)
    got = {name: len(ns) for name, ns in owned}
    want = {'x86 S12': 3, 'x86 S3': 8, 'X1/X2': 5, 'M C B R G': 13, 'main': 3}
    if {k: got[k] for k in want} != want or sum(want.values()) != 32:
        fails.append('L1: v1.1.2 x86 read %s, PRICE-MUSL-M2-X86 states %s' % ({k: got[k] for k in want}, want))
    # L2: every range form in use reads its whole range (a fixture per form; chain 0's files also cite most range members singly,
    # so a dropped form is invisible there)
    for text in ('bf-10..12', 'bf-10 … bf-12', 'bf-10 to bf-12', 'bf-10–12', 'bf-10…12', 'bf-10 … 12', 'bf-10..bf-12'):
        if cites(text) != {10, 11, 12}:
            fails.append('L2: %r read %s, not {10, 11, 12}' % (text, sorted(cites(text))))
    # (row 924) a range wider than 60 is a population, not a run: its two ends only, reported
    try:
        w = []
        if cites('population bf-10..bf-100: 91 logs', wide=w) != {10, 100} or w != [(10, 100)]:
            fails.append('L2: a wide range read %s, reported %s, not {10, 100} and [(10, 100)]'
                         % (sorted(cites('bf-10..bf-100')), w))
    except Refuse as e:
        fails.append('L2: a wide range refused the run (%s)' % e)
    # (row 924) every bf-N.log in logs/ reads present: bf-001..bf-099 are stored zero-padded
    names = [int(m.group(1)) for m in (re.match(r'bf-(\d+)\.log$', x) for x in os.listdir(LOGS)) if m]
    missing = [n for n in names if not exists(n)]
    if not names or missing:
        fails.append('L3: %d of %d log names in logs/ read absent (first %s)' % (len(missing), len(names), missing[:3]))
    # L3: a span with a cited number that has no log (bf-99999999 never exists) reads it ABSENT and counts it in no stage
    try:
        o2, u2, a2 = attribute((99999999, 99999999), [('a', ['x'])], lambda f: 'bf-99999999')
        if a2 != [(99999999, True)] or any(ns for _, ns in o2):
            fails.append('L3: a cited number with no log read owned %s absent %s' % (o2, a2))
    except Exception as e:   # a crash is not a reading
        fails.append('L3: a cited number with no log crashed the tool (%s: %s)' % (type(e).__name__, e))
    o, u, _ = attribute((941, 942), [('a', ['x']), ('b', ['y'])], lambda f: {'x': 'bf-941 bf-942', 'y': 'bf-941 bf-942'}[f])
    if [len(ns) for _, ns in o] != [2, 0]:
        fails.append('L4: a log cited at two stages was not counted once, at the earlier (%s)' % o)
    # L5 (row 918): bf-668 is uncited in P's span and cited by Q, so it reads OWNED BY Q's stage; P's own logs are P's
    two = [('P', (667, 669), [('a', ['x'])]), ('Q', (668, 668), [('b', ['y'])])]
    rd = lambda f: {'x': 'bf-667 bf-669', 'y': 'bf-668'}[f]
    own = ownership(two, rd)
    _, u5, _ = attribute((667, 669), [('a', ['x'])], rd)
    if u5 != [668] or own.get(668) != [('Q', 'b')] or own.get(667) != [('P', 'a')]:
        fails.append('L5: uncited %s, owners of 667/668 %s / %s, not [668], P a / Q b' % (u5, own.get(667), own.get(668)))
    for f in fails:
        print('SELFTEST FAIL', f)
    print('SELFTEST %s: %d of 5 arms' % ('PASS' if not fails else 'FAIL', 5 - len({f.split(':')[0] for f in fails})))
    return 0 if not fails else 1


def main(argv):
    if argv[1:2] == ['--selftest']:
        return selftest()
    if argv[1:2] == ['--chains']:
        if len(argv) != 3 or not argv[2].isdigit() or not 1 <= int(argv[2]) <= len(CHAINS):
            raise Refuse('--chains takes one K in 1..%d' % len(CHAINS))
        report(int(argv[2]))
        return 0
    report()
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except Refuse as e:
        print('REFUSED: %s' % e)
        sys.exit(5)
