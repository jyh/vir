"""row 836 (PREDICTIONS-T-DNRULES DR8): T's terms for musl __dn_expand against the NATIVE census (row 835), case by case.

usage (from brownfield/): python3 -I object-MUSL/dn_t_agree.py T.py BUILD_DIR VERSIONS [--live-load] [--hardened]
  --live-load  (row 837, PREDICTIONS-T-LIVELOAD LL6) adds liveload=True, which v1.1.2 needs; without it the run is row 836's
  --hardened   (row 838, PREDICTIONS-DN-0A) adds the c-ares whole's HARDENED intake, read from tools/cut_planner.py's EXTRA entry
               `cares_whole_j` (never typed here): the stage-0a terms' mode. Without it every printed line is row 837's
  T.py      the translator to read (tools/llvm2s1.py, or a mutant's copy: the control)
  BUILD_DIR outside the tree; dn_census.py's build() writes the native binary there
  VERSIONS  v1 | v2 | v1,v2   (v1 = object-MUSL/dn_expand.O0.ll, v1.1.1 under D1; v2 = dn_expand_fixed.O0.ll, v1.1.2 under D1)
The cases and the native runner are dn_census.py's own (TARGETED, then the POPULATION of 600 drawn with seed 834), IMPORTED, not
copied. T's term: mode {layer, nodefault, capvar} with --one-region base:end,src --ptr-eq --int-phi, run by T's own interp: the
message a region of exactly its length at 1000, dest a region of exactly max(space, 0) bytes at 100000 filled with 0xAA (the
native block's fill), end = n and src as Int offsets. A case AGREES when:
  native `RET r` + dest bytes   <->  T done, returning r (bits 32 read signed), dest's cells equal byte for byte
  native ASAN at <block>+o      <->  T stuck at a load or store fault in that block's region at offset o
  native HANG (1 s)             <->  T out of fuel (FUEL steps); the most steps any finishing run took is printed beside it
Anything else is a DISAGREEMENT (printed). rc 1 when any case disagrees, 0 otherwise.
LIMIT: a fault is matched by its region and offset; the access kind (READ/WRITE) is printed, not compared (a movechk probe READS
where the native WRITES, row 835's card). A HANG is matched by fuel exhaustion, which shows no cycle (the cycle lemma is L2's).
"""
import hashlib
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FUEL = 400000
MSG0, DEST0 = 1000, 100000


def load(path, name, argv=None):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    if argv is not None:
        old, sys.argv = sys.argv, argv
    try:
        spec.loader.exec_module(m)
    finally:
        if argv is not None:
            sys.argv = old
    return m


def t_outcome(T, prog, msg, src, space):
    cap = max(space, 0)
    H = {MSG0 + i: b for i, b in enumerate(msg)}
    H.update({DEST0 + j: 0xAA for j in range(cap)})
    r = T.interp(prog, {'base': ('cap', MSG0), 'end': len(msg), 'src': src, 'dest': ('cap', DEST0), 'space': space},
                 {'H': H, 'R': {MSG0: len(msg), DEST0: cap}}, fuel=FUEL)
    if r[0] == 'done':
        v = r[1]
        val = T._sx(v[2], 32) if v[0] == 'bits' and v[1] == 32 else None
        return ('RET', val, [r[3]['H'].get(DEST0 + j) for j in range(cap)], r[2])
    if r[0] == 'fuel':
        return ('HANG',)
    m = re.match(r'(load|store) index fault p=(\d+) i=(-?\d+)', r[1])
    if m:
        blk = {MSG0: 'MSG', DEST0: 'DEST'}.get(int(m.group(2)), '?')
        return ('FAULT', m.group(1), blk, int(m.group(3)))
    return ('STUCK', r[1])


def agree(nat, t):
    if nat[0] == 'RET':
        want = [int(h, 16) for h in nat[2].split(',') if h]
        return t[0] == 'RET' and t[1] == nat[1] and t[2] == want
    if nat[0] == 'ASAN':
        return t[0] == 'FAULT' and t[2] == nat[3] and t[3] == nat[4]
    if nat[0] == 'HANG':
        return t[0] == 'HANG'
    return False


def main():
    T = load(sys.argv[1], 'T')
    dnc = load(os.path.join(HERE, 'dn_census.py'), 'dn_census', ['dn_census.py', sys.argv[2]])
    dnc.build()
    files = {'v1': 'dn_expand.O0.ll', 'v2': 'dn_expand_fixed.O0.ll'}
    cases = list(dnc.TARGETED) + dnc.population()
    bad = 0
    tsha = hashlib.sha256(open(sys.argv[1], 'rb').read()).hexdigest()[:16]
    where = sys.argv[1].split('/brownfield/')[-1] if '/brownfield/' in os.path.abspath(sys.argv[1]) else 'a copy outside the tree'
    extra = {'liveload': True} if '--live-load' in sys.argv[4:] else {}
    base = dict(layer=True, nodefault=True, capvar=True)
    if '--hardened' in sys.argv[4:]:
        cp = load(os.path.join(os.path.dirname(HERE), 'tools', 'cut_planner.py'), 'cut_planner')
        hard = [p for p in cp.EXTRA if p[0] == 'cares_whole_j'][0][2]
        base = dict(base, **hard)
        print('dn_t_agree: HARDENED intake = cut_planner EXTRA cares_whole_j: %s' % ', '.join(k for k, v in hard.items() if v))
    print('dn_t_agree: T = %s (sha256/16 %s); mode {%s} + one-region base:end,src, ptr-eq, int-phi%s; fuel %d; '
          '%d cases' % (where, tsha, ', '.join(k for k, v in base.items() if v), ', live-load' if extra else '', FUEL, len(cases)))
    for rel in sys.argv[3].split(','):
        prog, info, _ = T.translate(open(os.path.join(HERE, files[rel])).read(), oneregion='base:end,src', ptreq=True,
                                    intphi=True, **dict(base, **extra))
        counts, dis, most = {}, 0, 0
        for name, msg, src, space in cases:
            nat = dnc.run(rel, msg, src, space)
            t = t_outcome(T, prog, msg, src, space)
            if t[0] == 'RET':
                most = max(most, t[3])
            ok = agree(nat, t)
            counts[nat[0]] = counts.get(nat[0], 0) + 1
            if not ok:
                dis += 1
                print('  DISAGREE %s %s src=%d space=%d native=%s T=%s' % (rel, name, src, space, dnc.show(nat),
                                                                      t if t[0] != 'RET' else ('RET', t[1], '...')))
            elif nat[0] == 'ASAN':
                print('  fault %s %s: native %s %s+%d, T %s %s+%d' % (rel, name, nat[2], nat[3], nat[4], t[1], t[2], t[3]))
        bad += dis
        print('dn_t_agree %s (%s): %s; disagreements %d; most steps of a finishing run %d (fuel %d)'
              % (rel, files[rel], ' · '.join('%s %d' % kv for kv in sorted(counts.items())), dis, most, FUEL))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
