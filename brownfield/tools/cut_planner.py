#!/usr/bin/env python3
"""cut_planner.py — STATUS-vir row 610: a stage-3 CUT PLANNER, scored against PREDICTIONS-CUT-PLANNER (pinned 7aeafff).

usage: python3 -I tools/cut_planner.py [--arms]     (any cwd; T is tools/llvm2s1.py beside this file)
       python3 -I tools/cut_planner.py --selftest   (the arms that must go red: a wrong flag, a typed slot, a split dispatcher)

No Lean is run. For each of the six programs it builds T's stage-3 term with the flags declared in PROGRAMS, REFUSES unless T's
`--lean` text equals the committed TL file byte for byte (the pin's subject control, CP1), walks every dispatcher block arm by arm,
and scores each block by the pinned rule. `--arms` also prints every arm of every block.

THE MAPPING OF bf-330's ARM ONTO block_map's PRINTOUT (written before this tool's first counting run, as row 610 asks):
- block_map.py's dispatcher loop takes ANY `ite` whose condition is an `eq` prim as a tag test. Under `--no-default` T ends the
  tag chain with the LAST block's body (llvm2s1.py, `disp = bodies[-1][1] if nodefault`), so m2's last block, while.end (tag 9),
  is the chain's final else. It begins with movechk's guard `ite eq[add[x.3, (1,)], (0,)]` (t + 1 = 0). block_map consumes that
  guard as a tag test: it prints the guard's THEN arm as "=== block 9 (while.end)" and its ELSE arm as "=== default (block 10)",
  and the guard itself is printed nowhere. PREDICTIONS-M2-SRC (pin 78a669a) recorded the same: "its '11' is 10 Lean blocks".
- So "m2's default" in the pin is T's tag 9 (Lean y9R, mvRet), and bf-330's ten in-block steps are: 1 the unprinted guard
  (ELSE, t + 1 ≠ 0), then the nine printed lines of "default (block 10)" down its ELSE arm: 2 letE cv24, 3 load mc2 (the probe),
  4 letE cv23, 5 store st3, 6 ite eq[add[add[x.3, (1,)], (-1,)], (0,)] (ELSE, t ≠ 0), 7 letE cv22, 8 load mc6 (the probe; bf-330
  says step 8 passes), 9 letE cv21, 10 store st7 (bf-330's c10, "the final store"). The ret is outside the walk.
- This tool therefore does NOT reuse block_map's loop. A tag test is exactly `eq[x.0, (k,)]` with k the next tag, T's own form;
  the tool refuses unless it finds len(labels) blocks. It runs block_map itself on each program and reports where its header
  count differs from T's block count (the split above), so the two printouts are mapped by the tool, not by a reader.

THE RULE (PREDICTIONS-CUT-PLANNER, quoted in substance; that file is the authority):
- A STEP is an `ite`, `letE` or `letOp` node on a block arm (every letOp, the `.m` ops block_map prints only under --all-ops
  included); the `ret` and the JUMP are leaves, outside the walk.
- A FREE step is a `load`/`store` whose OFFSET operand (argument 1; T writes [cap, offset] and [cap, offset, value]) names a state
  slot x.i with i ≥ 1, or an `ite` whose condition names one. letE and `.m` ops are never free. "Names" is syntactic, as block_map
  prints it: a bound variable (cv…, cmp…) names no slot.
- A block's SCORE is the most free steps on any one arm; RAW is the most steps on any one arm.
- θ is CALIBRATED, never typed: the CROSSING k is read from bf-330's own log (the first `error` site, mapped into the probe file's
  theorem c<k>; the probe file's sha256 must match the log's header), the calibration arm is the arm of m2's default that the
  probe walked (its hypotheses 0 ≤ t and t ≠ 0: the branch at each `ite` is DECIDED by evaluating the condition at t = 1, t the
  layout slot `to`), and θ = the free steps among that arm's first k steps. The arm's length must equal the probe's largest cut.
- A block is FLAGGED iff SCORE ≥ θ; RAW-FLAGGED (CP4) iff RAW ≥ k.
- The validation sets are PARSED from the pin's own bytes (POSITIVES, CALIBRATION, REPORTED; everything else is a NEGATIVE).

What it does NOT see: the cost of a step (a profile does: tools/hb_profile.py), the Lean proof's own shape (by_cases, splits,
cuts already in a pin), and the kernel (sum_copy b4's failure was a kernel timeout; it is REPORTED, never scored). A flagged
NEGATIVE is printed for the pin's read of its Src file; this tool never moves a block between sets.
"""
import contextlib
import hashlib
import importlib.util
import io
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PIN = os.path.join(ROOT, 'PREDICTIONS-CUT-PLANNER.md')
PROBE = os.path.join(ROOT, 'attempts', 'SrcMvY9Probe.lean')
PROBE_LOG = os.path.join(ROOT, 'logs', 'bf-330.log')

BASE = dict(layer=True, nodefault=True, capvar=True)
# (pin's name, .ll, translate flags, committed TL file); the flags were found by the 137th head's scratch search and are TESTED here
PROGRAMS = [
    ('crc32', 'object-CRC32/crc32_z.O0.ll', dict(BASE), 'Brownfield/TL_crc32_cv.lean'),
    ('strlcpy', 'object-STRLCPY/strlcpy.O0.ll', dict(BASE, movechk=True), 'Brownfield/TL_strlcpy_mcv.lean'),
    ('D6', 'object-SUDO/unescape_packed_fixed.O0.ll', dict(BASE, movechk=True), 'Brownfield/TL_unesc_packed_fixed_mcv.lean'),
    ('adler', 'object-ADLER/adler32_z.O0.ll', dict(BASE), 'Brownfield/TL_adler_cv.lean'),
    ('sum_copy', 'object/sum_copy.O0.ll', dict(BASE, framecap=True), 'Brownfield/TL_sum_copy_fcv.lean'),
    ('m2', 'object-SUDO/unescape_one_m2.O0.ll', dict(BASE, movechk=True), 'Brownfield/TL_unesc_m2_mcv.lean'),
]
CALIB_PROG, CALIB_SLOT_NAME = 'm2', 'to'   # PREDICTIONS-M2-SRC: "t is to's offset into user_args"
FLAG_ARGV = dict(layer='--layer', nodefault='--no-default', capvar='--cap-var', movechk='--movechk', framecap='--frame-cap',
                 poison_join='--poison-join', heapcap='--heap-cap', outtag='--out-tag', gepchain='--gep-chain',
                 intag='--in-tag', retheap='--ret-heap',
                 oneregion='--one-region', ptreq='--ptr-eq', intphi='--int-phi', liveload='--live-load',   # row 839: musl's four
                 voidret='--void-ret', boolnot='--bool-not')   # row 916: row 910's two opt-in rules


def flag_argv(flags):
    """T's command line for a flag dict (row 827): `--in-tag` carries its K, as T's main reads it; every other flag is bare.
    A dict with no `intag` renders exactly as the join over FLAG_ARGV did before (the old call sites' bytes).
    Row 839: `--one-region` carries its spec (BASE:P1,P2), as T's main reads it."""
    out = []
    for f, v in flags.items():
        if v:
            out.append(FLAG_ARGV[f])
            if f == 'intag':
                out.append(str(int(v)))
            elif f == 'oneregion':
                out.append(v)
    return out
# REGISTERED FOR PRICING, NEVER SCORED (STATUS-vir row 787 step 4): weighted_planner.py --price NAME reads these, with the same
# subject control (CP1) against the committed TL file. They are in none of the pin's sets, and main() above never reads this list,
# so every scored output is unchanged. The whole of c-ares ares_create_query 1.12.0 (the W twin, PRICE-CARES-WHOLE), as T
# accepts it (row 788) and with the hardened intake flags of PREDICTIONS-HARDENED-KJ-0's recipe added (movechk, poison_join).
EXTRA = [
    ('cares_whole', 'object-CARES/cares_create_query_w.O0.ll', dict(BASE, heapcap=True, outtag=True, gepchain=True),
     'Brownfield/TL_cares_whole_cv.lean'),
    ('cares_whole_j', 'object-CARES/cares_create_query_w.O0.ll',
     dict(BASE, movechk=True, poison_join=True, heapcap=True, outtag=True, gepchain=True), 'Brownfield/TL_cares_whole_mcvj.lean'),
] + [
    # row 790, the WALKED retro-check: the HARDENED programs already proved through stage 3 (each the TL file its Src*j.lean
    # reaches); the flags are the smallest set, searched over six, that regenerates the TL file byte for byte (CP1 re-checks it)
    (tl[3:], ll, dict(BASE, **{f: True for f in extra}), 'Brownfield/%s.lean' % tl) for tl, ll, extra in [
        ('TL_adler_cvj', 'object-ADLER/adler32_z.O0.ll', ['poison_join']),
        ('TL_crc32_cvj', 'object-CRC32/crc32_z.O0.ll', ['poison_join']),
        ('TL_strlcpy_mcvj', 'object-STRLCPY/strlcpy.O0.ll', ['movechk', 'poison_join']),
        ('TL_sum_copy_fcvj', 'object/sum_copy.O0.ll', ['framecap', 'poison_join']),
        ('TL_unesc_m2_mcvj', 'object-SUDO/unescape_one_m2.O0.ll', ['movechk', 'poison_join']),
        ('TL_unesc_packed_fixed_mcvj', 'object-SUDO/unescape_packed_fixed.O0.ll', ['movechk', 'poison_join']),
        ('TL_unesc_packed_mcvj', 'object-SUDO/unescape_packed.O0.ll', ['movechk', 'poison_join']),
        ('TL_unesc_packed_b1_mcvj', 'object-SUDO/unescape_packed_b1.O0.ll', ['movechk', 'poison_join']),
        ('TL_cares_count_mcvj', 'object-CARES/cares_count.O0.ll', ['movechk', 'poison_join']),
        ('TL_cares_count_a1_mcvj', 'object-CARES/cares_count_a1.O0.ll', ['movechk', 'poison_join']),
        ('TL_cares_encode_mcvj', 'object-CARES/cares_encode.O0.ll', ['movechk', 'poison_join']),
        ('TL_cares_encode_fixed_mcvj', 'object-CARES/cares_encode_fixed.O0.ll', ['movechk', 'poison_join']),
        ('TL_cares_size_fixed_mcvj', 'object-CARES/cares_size_fixed.O0.ll', ['poison_join'])]] + [
    # row 827 (stage 3 of sudo set_cmnd's FIXED W twin): the term every row-823/825 Lean file reads, under W0A's flags
    # (tools/unesc_w_labels.py's `w`, the hardened intake with --in-tag 2 and --ret-heap). DECLARED wherever it is cited: under
    # --in-tag the caller's pointer array holds TAGS, not addresses, so the program is not byte-for-byte sudo's caller.
    ('unesc_w_fixed_j', 'object-SUDO/unescape_fixed_w.O0.ll',
     dict(BASE, movechk=True, poison_join=True, heapcap=True, outtag=True, gepchain=True, intag=2, retheap=True),
     'Brownfield/TL_unesc_w_fixed_mcvj.lean')] + [
    # row 839 (PRICE-MUSL-DN-0B): musl __dn_expand's two hardened terms, RESULTS-DN-0A's objects, under the c-ares whole's intake
    # + the four musl rules (rows 836-837). ASSUMED wherever cited (B1): end and src are offsets into base's region within its length.
    (nm, ll, dict(BASE, movechk=True, poison_join=True, heapcap=True, outtag=True, gepchain=True, oneregion='base:end,src',
                  ptreq=True, intphi=True, liveload=True), tl) for nm, ll, tl in [
        ('dn_v1_j', 'object-MUSL/dn_expand.O0.ll', 'Brownfield/TL_dn_expand_mcvj.lean'),
        ('dn_v2_j', 'object-MUSL/dn_expand_fixed.O0.ll', 'Brownfield/TL_dn_expand_fixed_mcvj.lean'),
        # row 863: the AGENT-WRITTEN fix M2 (DESIGN-MUSL-AGENT-FIX; tools/mk_musl_m2.py), under the same flags as its v1.1.1
        ('dn_m2_j', 'object-MUSL/dn_expand_m2.O0.ll', 'Brownfield/TL_dn_expand_m2_mcvj.lean')]]
# PRICED (row 916): a program registered for PRICING ONLY, kept OUT of EXTRA by construction. EXTRA's flag sets are the RECORD
# modes of object-NEXT887/reach_887.py (and its kit's recorded outputs) and the rows the x86 censuses select from, so an entry
# there would add a mode to every reach run. Read by weighted_planner.py --price and block_tree.py only.
PRICED = [
    # PRICE-CJSON (pinned e8a2b4bd): cJSON_Minify v1.7.10 under the row-790 hardened recipe plus row 910's `--void-ret` (`ret void`
    # read as `ret i32 0`, a DECLARED DEVIATION) and, since row 917 (PREDICTIONS-T-BOOLNOT-LAYER), `--bool-not`, which now reads
    # the `/*` loop's `xor i1 %36, true` as `not A` in layer mode (at f9dc064b it read no line there: PC2). Not through x86.
    ('cjson_j', 'object-NEXT887/obj/cjson_minify_v1710.O0.ll',
     dict(BASE, movechk=True, poison_join=True, voidret=True, boolnot=True), 'Brownfield/TL_cjson_minify_mcvj.lean')]


class Refuse(Exception):
    pass


def load_mod(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


T = load_mod('llvm2s1')
BM = load_mod('block_map')
short = BM.short


# ---------------------------------------------------------------- the term
def slots(o):
    """The state slots x.i an operand names (syntactically, as block_map prints them)."""
    if isinstance(o, tuple) and o and o[0] in ('fst', 'snd'):
        path, x = [], o
        while isinstance(x, tuple) and x and x[0] in ('fst', 'snd'):
            path.append(x[0])
            x = x[1]
        if x == ('var', 'x'):
            if path[0] == 'fst' and all(p == 'snd' for p in path[1:]):
                return {len(path) - 1}
            raise Refuse('a state TAIL %s in an operand: not a slot form the pinned rule knows' % short(o))
        return slots(x)
    if isinstance(o, (tuple, list)):
        out = set()
        for e in o:
            if isinstance(e, (tuple, list)):
                out |= slots(e)
        return out
    return set()


def is_free_offset(op, args):
    return op in ('load', 'store') and any(i >= 1 for i in slots(args[1]))


def node_step(c):
    """(kind, text, free) for an internal node; None for a leaf."""
    t = c[0]
    if t in ('ret', 'app'):
        return None
    if t == 'letE':
        if c[1][0] != 'ret':
            raise Refuse('a letE whose bound code is %s (movechk_join shape): not walked by the pinned rule' % c[1][0])
        if c[2] == 'x':
            raise Refuse('a letE binds the state name x')
        return ('letE', 'letE %s := %s' % (c[2], short(c[1][1])), False)
    if t == 'letOp':
        op = c[1]
        if c[3] == 'x':
            raise Refuse('a letOp binds the state name x')
        if isinstance(op, str):
            return (op, 'letOp %s %s [%s]' % (c[3], op, ', '.join(short(a) for a in c[2])), is_free_offset(op, c[2]))
        return ('m', 'letOp %s m:%s' % (c[3], repr(op[1:])[:40]), False)
    if t == 'ite':
        return ('ite', 'ite ' + short(c[1]), any(i >= 1 for i in slots(c[1])))
    raise Refuse('an unknown node %r in a block' % (t,))


def child(c):
    return {'letE': lambda: c[3], 'letOp': lambda: c[4]}[c[0]]()


def arms(c, prefix=()):
    """Every arm head → leaf: a tuple of (kind, text, free, branch) steps, then the leaf's text."""
    st = node_step(c)
    if st is None:
        yield prefix, ('ret ' + short(c[1])) if c[0] == 'ret' else ('JUMP ' + short(c[2]))
    elif c[0] == 'ite':
        yield from arms(c[2], prefix + (st + ('then',),))
        yield from arms(c[3], prefix + (st + ('else',),))
    else:
        yield from arms(child(c), prefix + (st + ('',),))


def build(name, ll, flags, tl):
    prog, info, _ = T.translate(open(os.path.join(ROOT, ll)).read(), **flags)
    want = open(os.path.join(ROOT, tl), 'rb').read()
    m = re.search(rb'^def (\w+)_body : Code :=$', want, re.M)
    if not m:
        raise Refuse('%s: no `def <name>_body : Code :=` line in %s' % (name, tl))
    got = T.lean_file(prog, info, m.group(1).decode()).encode('utf-8')
    return prog, info, got == want, len(want), hashlib.sha256(want).hexdigest()[:12], m.group(1).decode()


def blocks_of(prog, info, nodefault=True):
    entry = prog
    while entry[0] in ('letOp', 'letE'):
        entry = entry[4] if entry[0] == 'letOp' else entry[3]
    body, out, k = entry[1][3], [], 0
    labels = info['labels']
    last = len(labels) - 1 if nodefault else len(labels)
    while k < last:
        c = body[1]
        if not (body[0] == 'ite' and c == ('prim', 'eq', [('fst', ('var', 'x')), ('int', k)])):
            raise Refuse('dispatcher: expected the tag test eq[x.0, (%d,)] at tag %d, found %s' % (k, k, short(c) if body[0] == 'ite' else body[0]))
        out.append((k, labels[k], body[2]))
        body, k = body[3], k + 1
    if nodefault:
        out.append((k, labels[k], body))   # the chain's final else IS the last block (llvm2s1.py, nodefault)
    if len(out) != len(labels):
        raise Refuse('dispatcher: %d blocks for %d labels' % (len(out), len(labels)))
    return out


def block_map_headers(ll, flags):
    argv = ['block_map.py', os.path.join(ROOT, ll)] + flag_argv(flags)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = BM.main(argv)
    if rc != 0:
        raise Refuse('block_map rc %d on %s' % (rc, ll))
    return sum(1 for ln in buf.getvalue().splitlines() if ln.startswith('=== '))


# ---------------------------------------------------------------- the calibration
def ev(o, env):
    t = o[0]
    if t == 'int':
        return o[1]
    if t in ('fst', 'snd'):
        s = slots(o)
        if len(s) != 1 or next(iter(s)) not in env:
            raise Refuse('calibration: cannot evaluate %s' % short(o))
        return env[next(iter(s))]
    if t == 'prim' and o[1] in ('add', 'sub', 'eq'):
        a, b = (ev(x, env) for x in o[2])
        return {'add': a + b, 'sub': a - b, 'eq': a == b}[o[1]]
    raise Refuse('calibration: a condition this evaluator does not decide: %s' % short(o))


def decided_arm(c, env):
    steps = []
    while True:
        st = node_step(c)
        if st is None:
            return steps
        if c[0] == 'ite':
            b = ev(c[1], env)
            steps.append(st + ('then' if b else 'else',))
            c = c[2] if b else c[3]
        else:
            steps.append(st + ('',))
            c = child(c)


def crossing():
    """(k, the probe's largest cut, every error site → theorem) from bf-330's log and the probe file it built."""
    log = open(PROBE_LOG, encoding='utf-8').read().splitlines()
    m = re.search(r'file=attempts/SrcMvY9Probe\.lean file_sha256=([0-9a-f]+)', log[0])
    probe = open(PROBE, 'rb').read()
    if not m or hashlib.sha256(probe).hexdigest()[:len(m.group(1))] != m.group(1):
        raise Refuse('crossing: bf-330.log does not name the probe file at its present bytes')
    exits = [ln.strip() for ln in log if ln.startswith('saltbuild EXIT=')]
    if not exits or exits[-1] != 'saltbuild EXIT=1':
        raise Refuse('crossing: bf-330 is not an EXIT=1 run (%r)' % exits[-1:])
    starts = [(i + 1, mm.group(1)) for i, ln in enumerate(probe.decode('utf-8').split('\n'))
              for mm in [re.match(r'theorem (c\d+|cfull|cz) ', ln)] if mm]
    sites = []
    for ln in log:
        e = re.match(r'attempts/SrcMvY9Probe\.lean:(\d+):\d+: error', ln) or re.match(r'error: attempts/SrcMvY9Probe\.lean:(\d+):\d+:', ln)
        if e:
            n = int(e.group(1))
            sites.append((n, [nm for s, nm in starts if s <= n][-1]))
    cuts = sorted(int(nm[1:]) for _, nm in starts if re.fullmatch(r'c\d+', nm))
    failing = sorted({int(nm[1:]) for _, nm in sites if re.fullmatch(r'c\d+', nm)})
    if not failing or cuts != list(range(1, cuts[-1] + 1)):
        raise Refuse('crossing: no failing cut, or the cuts are not 1..n (%r, %r)' % (cuts, failing))
    if any(k not in failing for k in range(failing[0], cuts[-1] + 1)):
        raise Refuse('crossing: a cut past the first failing one is green (%r)' % failing)
    return failing[0], cuts[-1], sites


# ---------------------------------------------------------------- the pin's sets
def pin_sets():
    txt = open(PIN, encoding='utf-8').read()
    lines = txt.split('\n')
    i = next(j for j, l in enumerate(lines) if l.startswith('- **POSITIVES**'))
    pos = []
    for l in lines[i + 1:]:
        if not l.startswith('  - '):
            break
        m = re.match(r'  - (\w+) blocks? (\d+)(?: and (\d+))? \(', l)
        if not m:
            raise Refuse('pin: a POSITIVES line this parser does not read: %r' % l)
        pos += [(m.group(1), int(g)) for g in m.groups()[1:] if g]
    cal = re.search(r'^- \*\*CALIBRATION, not scored:\*\* (\w+)\'s default\.$', txt, re.M)
    rep = re.search(r'^- \*\*REPORTED, not scored:\*\* (\w+) block (\d+)\.', txt, re.M)
    if not (cal and rep):
        raise Refuse('pin: the CALIBRATION or REPORTED line moved')
    return pos, cal.group(1), (rep.group(1), int(rep.group(2))), hashlib.sha256(txt.encode('utf-8')).hexdigest()[:12]


# ---------------------------------------------------------------- the run
def fmt_arm(steps, leaf, upto=None):
    out = []
    for n, (kind, text, free, br) in enumerate(steps, 1):
        mark = ('FREE ' if free else '     ') + ('%-4s' % br)
        out.append('    %2d %s %s%s' % (n, mark, text, '   <- the crossing' if upto == n else ''))
    out.append('       leaf %s' % leaf)
    return out


def main(argv):
    if '--selftest' in argv:
        return selftest()
    show_arms = '--arms' in argv
    pos, cal_prog, rep, pin_sha = pin_sets()
    print('PIN PREDICTIONS-CUT-PLANNER.md sha256/12=%s: POSITIVES %s; CALIBRATION %s default; REPORTED %s b%d; NEGATIVES every other block'
          % (pin_sha, ', '.join('%s b%d' % p for p in pos), cal_prog, rep[0], rep[1]))
    names = [p[0] for p in PROGRAMS]
    for p in pos + [rep, (cal_prog, 0)]:
        if p[0] not in names:
            raise Refuse('pin names a program this tool does not build: %s' % p[0])

    # CP1, the subject control: every program first, and the tool refuses before any count if one differs
    built, ok = {}, 0
    print('\n== SUBJECT (CP1): T --lean vs the committed TL file, byte for byte')
    for name, ll, flags, tl in PROGRAMS:
        prog, info, same, n, sha, lname = build(name, ll, flags, tl)
        ok += same
        built[name] = (prog, info)
        print('  %-8s %s  %s --name %s  (%s %d B sha256/12=%s)' % (
            name, 'IDENTICAL' if same else 'DIFFER   ', ' '.join(flag_argv(flags)), lname, tl, n, sha))
    print('  CP1 subject control: %d/%d IDENTICAL' % (ok, len(PROGRAMS)))
    if ok != len(PROGRAMS):
        print('REFUSED: the planner would count a term the proofs were not about')
        return 4

    # the block_map mapping, measured
    print('\n== block_map vs T: dispatcher blocks')
    for name, ll, flags, tl in PROGRAMS:
        prog, info = built[name]
        bl = blocks_of(prog, info)
        h = block_map_headers(ll, flags)
        last = bl[-1][2]
        split = last[0] == 'ite' and last[1][0] == 'prim' and last[1][1] == 'eq'
        if h != len(bl) + (1 if split else 0):
            raise Refuse('%s: block_map prints %d headers for %d blocks, split=%s: the mapping above does not hold' % (name, h, len(bl), split))
        print('  %-8s T %2d blocks, block_map %2d headers%s' % (
            name, len(bl), h, ('  (SPLIT: block_map prints tag %d (%s) as "block %d" + "default (block %d)", the arms of %s)'
                               % (bl[-1][0], bl[-1][1], bl[-1][0], bl[-1][0] + 1, 'ite ' + short(last[1]))) if split else ''))

    # the calibration
    k, maxcut, sites = crossing()
    print('\n== CALIBRATION: bf-330 (attempts/SrcMvY9Probe.lean at the log\'s sha), error sites → theorem: %s'
          % ', '.join('%d→%s' % s for s in sites))
    print('  first failing cut c%d; the probe\'s cuts c1..c%d' % (k, maxcut))
    prog, info = built[cal_prog]
    bl = blocks_of(prog, info)
    slot = [n for _, n in info['layout']].index(CALIB_SLOT_NAME) + 1
    dtag, dlab, dbody = bl[-1]
    arm = decided_arm(dbody, {slot: 1})
    arm0 = decided_arm(dbody, {slot: 0})
    print('  %s default = tag %d (%s); t = x.%d (layout %r); the arm decided at t = 1 (the probe\'s 0 ≤ t, t ≠ 0):'
          % (cal_prog, dtag, dlab, slot, CALIB_SLOT_NAME))
    for ln in fmt_arm(arm, '(ret)', upto=k):
        print(ln)
    if len(arm) != maxcut:
        raise Refuse('calibration: the decided arm has %d steps, the probe cut %d: the step notions differ' % (len(arm), maxcut))
    theta = sum(1 for s in arm[:k] if s[2])
    print('  CONTROL: the decided arm has %d steps = the probe\'s largest cut c%d (same step notion)' % (len(arm), maxcut))
    print('  the t = 0 arm (cz, green): %d steps, %d free' % (len(arm0), sum(1 for s in arm0 if s[2])))
    print('  θ = free steps among the first %d = %d;  RAW threshold (CP4) = k = %d' % (k, theta, k))

    # every block
    print('\n== BLOCKS: score = most FREE steps on one arm; raw = most steps on one arm; flagged iff score ≥ θ=%d' % theta)
    rows = []
    for name, ll, flags, tl in PROGRAMS:
        prog, info = built[name]
        for tag, lab, body in blocks_of(prog, info):
            al = list(arms(body))
            score = max(sum(1 for s in st if s[2]) for st, _ in al)
            raw = max(len(st) for st, _ in al)
            if name == cal_prog and tag == dtag:
                role = 'CAL'
            elif (name, tag) in pos:
                role = 'POS'
            elif (name, tag) == rep:
                role = 'REP'
            else:
                role = 'NEG'
            rows.append((name, tag, lab, role, score, raw, len(al), al))
            print('  %-8s b%-2d %-22s %s  score %2d  raw %2d  arms %2d  %s%s' % (
                name, tag, lab, role, score, raw, len(al), 'FLAGGED' if score >= theta else '       ',
                '  RAW≥%d' % k if raw >= k else ''))
            if show_arms or (role == 'NEG' and score >= theta):
                best = max(al, key=lambda a: (sum(1 for s in a[0] if s[2]), len(a[0])))
                for ln in fmt_arm(*best):
                    print(ln)
    for p in pos:
        if not any((r[0], r[1]) == p for r in rows):
            raise Refuse('pin positive %s b%d is not a block of T\'s term' % p)

    P = [r for r in rows if r[3] == 'POS']
    N = [r for r in rows if r[3] == 'NEG']
    pf = [r for r in P if r[4] >= theta]
    nf = [r for r in N if r[4] >= theta]
    nraw = [r for r in N if r[5] >= k]
    print('\n== SCORE (the pin\'s rows; a flagged NEGATIVE is owed a read of its Src file before CP3 is final)')
    print('  CP1 %s  %d/%d IDENTICAL' % ('HOLDS' if ok == len(PROGRAMS) else 'FALSE', ok, len(PROGRAMS)))
    print('  CP2 %s  θ = %d (≥ 4 predicted)' % ('HOLDS' if theta >= 4 else 'FALSE', theta))
    print('  CP3 %s  positives flagged %d/%d; negatives flagged %d of %d%s' % (
        'HOLDS' if len(pf) == len(P) and not nf else 'FALSE AT THE TOOL', len(pf), len(P), len(nf), len(N),
        ('; unflagged positives: ' + ', '.join('%s b%d (score %d)' % (r[0], r[1], r[4]) for r in P if r not in pf)) if len(pf) != len(P) else ''))
    if nf:
        print('      flagged negatives (each to be read against its Src file): ' + ', '.join('%s b%d (score %d)' % (r[0], r[1], r[4]) for r in nf))
    print('  CP4 %s  the raw count at k = %d flags %d negative(s)%s' % (
        'HOLDS' if nraw else 'FALSE', k, len(nraw), (': ' + ', '.join('%s b%d (raw %d)' % (r[0], r[1], r[5]) for r in nraw)) if nraw else ''))
    hn = max(N, key=lambda r: r[4])
    print('  CP5 profile: positives %s; highest negative %s b%d score %d; overlap %s' % (
        ', '.join('%s b%d=%d' % (r[0], r[1], r[4]) for r in P), hn[0], hn[1], hn[4],
        'YES (min positive %d ≤ max negative %d)' % (min(r[4] for r in P), hn[4]) if min(r[4] for r in P) <= hn[4] else 'none'))
    for r in rows:
        if r[3] == 'REP':
            print('  REPORTED %s b%d: score %d, raw %d (not scored)' % (r[0], r[1], r[4], r[5]))
    return 0


# ---------------------------------------------------------------- selftest: each arm must go red on its mutant
def selftest():
    fails = []

    def expect(c, msg):
        if not c:
            fails.append(msg)

    def slot(i):
        o = ('var', 'x')
        for _ in range(i):
            o = ('snd', o)
        return ('fst', o)
    # S1 the free classifier: a load at x.3 is free; at a constant, at a bound variable, or at the tag x.0 it is not
    expect(is_free_offset('load', [('var', 'cv'), slot(3)]), 'S1 load at x.3 not free')
    expect(is_free_offset('store', [('var', 'cv'), ('prim', 'sub', [('prim', 'add', [slot(3), ('int', 1)]), ('int', 1)]), ('int', 0)]),
           'S1 store at sub[add[x.3,1],1] not free')
    expect(not is_free_offset('load', [('var', 'cv'), ('int', 4)]), 'S1 load at a constant free')
    expect(not is_free_offset('load', [('var', 'cv'), ('var', 'j')]), 'S1 load at a bound variable free')
    expect(not is_free_offset('load', [slot(5), slot(0)]), 'S1 load at the tag (cap x.5) free')
    expect(not is_free_offset('store', [('var', 'cv'), ('int', 0), slot(3)]), 'S1 a store whose VALUE names x.3 free')
    # S2 the subject control goes red on a wrong flag (m2 without --movechk) and on the right flags against another file
    name, ll, flags, tl = [p for p in PROGRAMS if p[0] == 'm2'][0]
    expect(build(name, ll, flags, tl)[2], 'S2 m2 not IDENTICAL at its own flags')
    expect(not build(name, ll, dict(flags, movechk=False), tl)[2], 'S2 m2 IDENTICAL without --movechk')
    expect(not build(name, ll, flags, 'Brownfield/TL_unesc_packed_fixed_mcv.lean')[2], 'S2 m2 IDENTICAL to D6\'s file')
    # S3 the dispatcher refuses block_map's split: with the default kept (no --no-default) T's chain has one more test
    prog, info = build(name, ll, flags, tl)[:2]
    try:
        blocks_of(prog, info, nodefault=False)
        fails.append('S3 a --no-default term read as a fault-default chain was not refused')
    except Refuse:
        pass
    # S4 the calibration's slot is derived: evaluated at the tag slot instead, the arm differs or is refused
    dbody = blocks_of(prog, info)[-1][2]
    slot_to = [n for _, n in info['layout']].index(CALIB_SLOT_NAME) + 1
    good = decided_arm(dbody, {slot_to: 1})
    try:
        bad = decided_arm(dbody, {slot_to + 1: 1})
        expect(bad != good, 'S4 the arm did not depend on the slot')
    except Refuse:
        pass
    expect(decided_arm(dbody, {slot_to: 0}) != good, 'S4 t = 0 and t = 1 decide the same arm')
    print('SELFTEST %s: %d arm(s) failed%s' % ('PASS' if not fails else 'FAIL', len(fails), ''.join('\n  ' + f for f in fails)))
    return 0 if not fails else 1


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except Refuse as e:
        print('REFUSED: %s' % e)
        sys.exit(5)
