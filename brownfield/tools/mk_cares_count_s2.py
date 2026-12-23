#!/usr/bin/env python3
"""mk_cares_count_s2.py — STATUS-vir row 722 cares_count stage 2 (PREDICTIONS-CARES-COUNT-STATICS): StaticsKv, EnvKv, TransferKv
and the red attempts/StaticsKvMutL.lean, from this row's cares_size_fixed files (StaticsZv, EnvZv, TransferZv), never retyped.

usage: python3 -I tools/mk_cares_count_s2.py [--dry-run DIR | --derive]     (any cwd; paths from this file's location)

Each file's header comment (its first `/- … -/` block) is replaced whole; then ordered (old, new, count) replacements, `w:` marking
a whole-word rename; each must occur EXACTLY `count` times when applied, or the tool refuses (rc 2) and writes nothing. --derive
prints every measured count (ignoring the expected ones) and writes nothing. A residue check refuses any name of
cares_size_fixed's left in the output. Outputs are opened 'x' (they must not exist); --dry-run DIR writes into DIR instead.
The two terms have the same shape for these files (NO parameters, ONE cap); what differs is the value: cares_count's L2 claim
takes `hK : cntK name fn z < 2 ^ 31` where cares_size_fixed's took `hz63`, and returns `cntK` as `bits 32`.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')

H_STATICS = """/-
  STATUS-vir row 722 cares_count stage 2 (PREDICTIONS-CARES-COUNT-STATICS KS1, KS2): the static premises of S2B's
  `compile_refines_noovf` for cares_count's typed term `eTyK` (stage 1), and its link to the term the L2 proofs are about
  (`KV.eKv'`, stage 0b). This row's StaticsZv (the size function), re-aimed by tools/mk_cares_count_s2.py: NO parameters, ONE cap,
  Γ₀ = [CAP_name]. The proof text is StaticsZv's.
-/
"""
H_ENV = """/-
  STATUS-vir row 722 cares_count stage 2 (PREDICTIONS-CARES-COUNT-STATICS KS4): three of S2B `compile_refines_noovf`'s four
  semantic premises for cares_count's typed instance, as this row's EnvZv (tools/mk_cares_count_s2.py). `EnvRel` is ONE
  `VRel.cap`, by EnvAv's generic `envRel_cap1` (imported, not copied); `Layout` and `MemRel` are the ported loader's
  (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
"""
H_TRANSFER = """/-
  STATUS-vir row 722 cares_count stage 2 (PREDICTIONS-CARES-COUNT-STATICS KS3): cares_count's L2 value (stage 0b,
  `KV.cares_count_cv_value` over `eKv'`) carried onto the TYPED instance that S2B's chain compiles, through S1, as this row's
  TransferZv (tools/mk_cares_count_s2.py): a ⟶₂ `ret` of the typed instance is an IR `done` of its `lowerT` (`s1_refines`), which
  is `eKv'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eKv'` (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.
-/
"""
VDOC_OLD = """/-- ZS3: every ⟶₂ run of S2B's typed instance that returns, returns `strlen(name) + 2` as `bits 64` (z + 2, z the index of
  name's FIRST zero byte), with the region unchanged. cares_size_cv_value's hypotheses: the zero at z inside the region, no zero
  before it (NoZ), and z < 2^63. -/"""
VDOC_NEW = """/-- KS3: every ⟶₂ run of S2B's typed instance that returns, returns cntK (the VULNERABLE count of name's bytes before its
  FIRST zero at z) as `bits 32`, with the region unchanged. cares_count_cv_value's hypotheses: the zero at z inside the region,
  no zero before it (NoZ), and cntK < 2^31. -/"""

# (source, output, header, [(old, new, count)]) — counts DERIVED by --derive, never typed from belief
FILES = [
    ('StaticsZv', 'StaticsKv', H_STATICS, [
        ('import Brownfield.S2B.TypedZv', 'import Brownfield.S2B.TypedKv', 1),
        ('import Brownfield.GreenCaresSizeCvV', 'import Brownfield.GreenCaresCountCvV', 1),
        ('w:Γz', 'Γk', 2), ('w:eTyZ', 'eTyK', 3),
        ("ZV.eZv'", "KV.eKv'", 1),
        ("the L2 proofs' `eZv'` differ", "the L2 proofs' `eKv'` differ", 1),
        ('/-- ZS', '/-- KS', 4),
        ('w:zv_ok2', 'kv_ok2', 1), ('w:zv_hT', 'kv_hT', 1), ('w:zv_good', 'kv_good', 1), ('w:zv_hlen', 'kv_hlen', 1),
        ('w:zv_link', 'kv_link', 1),
    ] + [('#print axioms Brownfield.S2BS.zv_' + n, '#print axioms Brownfield.S2BS.kv_' + n, 1)
         for n in ('ok2', 'hT', 'good', 'hlen', 'link')]),
    ('EnvZv', 'EnvKv', H_ENV, [
        ('import Brownfield.S2B.StaticsZv', 'import Brownfield.S2B.StaticsKv', 1),
        ("cares_size_fixed's S2B instance", "cares_count's S2B instance", 1),
        ('`bits 64`', '`bits 32`', 1),
        ('w:Γz', 'Γk', 4), ('w:eTyZ', 'eTyK', 6), ('w:zvTr', 'kvTr', 2),
        ('w:zv_compile_noovf', 'kv_compile_noovf', 2), ('w:zv_typedB', 'kv_typedB', 1), ('w:zv_wfB', 'kv_wfB', 1),
        ('w:zv_fnOk', 'kv_fnOk', 1), ('w:zv_ok2', 'kv_ok2', 1), ('w:zv_hlen', 'kv_hlen', 1), ('w:zv_good', 'kv_good', 1),
        ('w:zv_hT', 'kv_hT', 1),
        ('#print axioms Brownfield.S2BE.zv_compile_noovf', '#print axioms Brownfield.S2BE.kv_compile_noovf', 1),
    ]),
    ('TransferZv', 'TransferKv', H_TRANSFER, [
        ('import Brownfield.S2B.StaticsZv', 'import Brownfield.S2B.StaticsKv', 1),
        ('import Brownfield.GreenCaresSizeCvV', 'import Brownfield.GreenCaresCountCvV', 1),
        ('open Brownfield.SL (NoZ)\n', 'open Brownfield.SL (NoZ)\nopen Brownfield.CK (cntK)\n', 1),
        ("/-- ZS3: the typed instance and `eZv'` have", "/-- KS3: the typed instance and `eKv'` have", 1),
        (VDOC_OLD, VDOC_NEW, 1),
        ('    (hz63 : z < 2 ^ 63)\n', '    (hK : cntK name fn z < 2 ^ 31)\n', 1),
        ('valOf (.const (.bits .w64 (BitVec.ofInt 64 (z + 2))) : Atom₂)',
         'valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK name fn z))) : Atom₂)', 1),
        ('ZV.cares_size_cv_value name z Ln fn hz0 hzL hzero hnz hz63', 'KV.cares_count_cv_value name z Ln fn hz0 hzL hzero hnz hK', 1),
        ("ZV.eZv'", "KV.eKv'", 2),
        ('w:eTyZ', 'eTyK', 3),
        ('w:zv_lowerT_link', 'kv_lowerT_link', 2), ('w:zv_frag_typed', 'kv_frag_typed', 2), ("w:zv_frag_eZv'", "kv_frag_eKv'", 2),
        ('w:zv_value_typed', 'kv_value_typed', 1),
    ] + [('#print axioms Brownfield.S2BS.' + a, '#print axioms Brownfield.S2BS.' + b, 1) for a, b in (
        ('zv_lowerT_link', 'kv_lowerT_link'), ('zv_frag_typed', 'kv_frag_typed'), ("zv_frag_eZv'", "kv_frag_eKv'"),
        ('zv_value_typed', 'kv_value_typed'))]),
]
RESIDUE = [r'ZV\.', 'eZv', 'eTyZ', 'zvTr', 'Γz', r'\bZS\d', r'\bzv_', 'cares_size', 'bits 64', r'\.w64', r'z \+ 2', 'hz63',
           'strlen']
# the red: StaticsKv with kv_link's cap list at `name + 1` (one cap: a different value, as adler's AS5)
RED_OLD = "raiseT (lowerT (instL 0 [.const (.cap name)] eTyK)) = KV.eKv' name := rfl"
RED_NEW = "raiseT (lowerT (instL 0 [.const (.cap (name + 1))] eTyK)) = KV.eKv' name := rfl"


def word(name):
    return r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(name)


def build(derive):
    outs, bad = {}, []
    for src, dst, hdr, reps in FILES:
        s = open(os.path.join(S2B, src + '.lean'), encoding='utf-8').read()
        m = re.match(r'/-\n.*?\n-/\n', s, re.S)
        if not m:
            bad.append('%s: no header block' % src)
            continue
        s = hdr + s[m.end():]
        for old, new, cnt in reps:
            if old.startswith('w:'):
                n = len(re.findall(word(old[2:]), s))
                s = re.sub(word(old[2:]), new, s)
            else:
                n = s.count(old)
                s = s.replace(old, new)
            if derive:
                print('%s %-40r measured %d typed %d%s' % (src, old[:40], n, cnt, '' if n == cnt else '   <-- MISMATCH'))
            elif n != cnt:
                bad.append('%s: %r occurs %d times, not %d' % (src, old[:50], n, cnt))
        left = [r for r in RESIDUE if re.search(r, s)]
        if left:
            bad.append('%s: residue %s' % (dst, left))
        outs[dst] = s
    return outs, bad


def main(argv):
    derive = '--derive' in argv
    outs, bad = build(derive)
    if derive:
        print('residue/header problems: %s' % (bad or 'none'))
        return 0
    if bad:
        print('mk_cares_count_s2: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    lines = outs['StaticsKv'].split('\n')
    hits = [i for i, l in enumerate(lines) if RED_OLD in l]
    if len(hits) != 1:
        print('mk_cares_count_s2: REFUSED, the kv_link line occurs %d times' % len(hits), file=sys.stderr)
        return 2
    red = list(lines)
    red[hits[0]] = red[hits[0]].replace(RED_OLD, RED_NEW)
    d = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    targets = [(os.path.join(d, n + '.lean') if d else os.path.join(S2B, n + '.lean'), t) for n, t in outs.items()]
    targets.append((os.path.join(d, 'StaticsKvMutL.lean') if d else os.path.join(ROOT, 'attempts', 'StaticsKvMutL.lean'),
                    '\n'.join(red)))
    for p, t in targets:
        with open(p, 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines, %d B)' % (os.path.relpath(p, ROOT) if not d else p, t.count('\n'), len(t.encode('utf-8'))))
    print('the red: line :%d changed; its rfl at :%d:%d' % (hits[0] + 1, hits[0] + 1, red[hits[0]].rindex('rfl')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
