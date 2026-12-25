#!/usr/bin/env python3
"""mk_x86_of_gen_j.py — STATUS-vir row 754 (PREDICTIONS-HARDENED-GJ-1): the HARDENED `_of_gen` twins, crc32_x86j, strlcpy_x86j
and unesc_x86j re-derived from G (`S3.B.G.compile_x86_noovf`), as tools/mk_x86_of_gen.py (row 583) did for the plain three.
HARDENED-CENSUS (row 752) found these three the only hardened x86 theorems on the composition route alone.

usage: python3 -I tools/mk_x86_of_gen_j.py [--dry-run OUT]   (run from brownfield/; writes Brownfield/S2B/X86GenCSj.lean, 'x')

Nothing program-specific is typed here:
  * each STATEMENT is copied byte for byte from its hardened file (X86Cvj, X86Svj, X86Uj), only the name changed to `…_of_gen`;
  * each PROOF is the plain `_of_gen` proof (X86GenCS.lean, X86Gen.lean) under a TOKEN MAP derived by aligning each plain file
    with its hardened twin (X86Cv/X86Cvj and InstCv/InstCvj; …Sv/…Svj; …Uv/…Uj: equal-length `replace` runs of difflib's token
    alignment, every pair printed, a plain token refused if it maps two ways), then `hbyte` inserted in each call whose hardened
    form takes it, at the argument position read from that call in the hardened files;
  * the opens of each section are the plain section's, under the same map.
Checks (refuse, rc 1): each statement re-extracted from the output equals its hardened source after the one rename; no
identifier of an output proof occurs in the plain pair while absent from the hardened pair (a stale plain name); the proof,
names mapped back and the inserted `hbyte`s removed, equals the plain proof token for token.
LIMITS: text, not elaboration; whether the output builds is the build's question."""
import difflib
import os
import re
import sys

S2B = 'Brownfield/S2B'
TOK = re.compile(r"[A-Za-z0-9_'.Ͱ-Ͽ₀-₟]+|[^\sA-Za-z0-9_'.Ͱ-Ͽ₀-₟]")
IDENT = re.compile(r"^[A-Za-z_Ͱ-Ͽ][A-Za-z0-9_'.Ͱ-Ͽ₀-₟]*$")
PROGS = [  # (plain x86 name, plain pairs' stems, hardened stems, file holding the plain _of_gen)
    ('crc32_x86', ['X86Cv', 'InstCv'], ['X86Cvj', 'InstCvj'], 'X86GenCS'),
    ('strlcpy_x86', ['X86Sv', 'InstSv'], ['X86Svj', 'InstSvj'], 'X86GenCS'),
    ('unesc_x86', ['X86Uv', 'InstUv'], ['X86Uj', 'InstUj'], 'X86Gen'),
]


def die(msg):
    raise SystemExit('mk_x86_of_gen_j: REFUSED, ' + msg)


def read(stem):
    return open(os.path.join(S2B, stem + '.lean'), encoding='utf-8').read()


def statement(text, name):
    lines = text.split('\n')
    i = [k for k, l in enumerate(lines) if l.startswith('theorem %s (' % name)]
    if len(i) != 1:
        die('`theorem %s (` on %d lines' % (name, len(i)))
    j = next(k for k in range(i[0], len(lines)) if lines[k].endswith(':= by'))
    return i[0], j, '\n'.join(lines[i[0]:j + 1])


def proof_and_opens(text, name):
    """The proof lines after the statement (to the first blank line), and the `open` lines of the enclosing section."""
    lines = text.split('\n')
    i, j, _ = statement(text, name)
    k = j + 1
    while k < len(lines) and lines[k].strip():
        k += 1
    s = max(m for m in range(i) if lines[m] in ('section', ) or lines[m].startswith('namespace '))
    opens = [l for l in lines[s:i] if l.startswith('open ')]
    return '\n'.join(lines[j + 1:k]), opens


def token_map(plain_stems, hard_stems):
    m = {}
    for p, h in zip(plain_stems, hard_stems):
        a, b = TOK.findall(read(p)), TOK.findall(read(h))
        for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
            if tag == 'replace' and i2 - i1 == j2 - j1:
                for x, y in zip(a[i1:i2], b[j1:j2]):
                    if IDENT.match(x) and IDENT.match(y):
                        if m.setdefault(x, y) != y:
                            die('plain token %r maps to %r and %r' % (x, m[x], y))
    return m


def hbyte_positions(hard_stems):
    """For each call in the hardened files that passes `hbyte` (a head ending `_noFaultP`, `_value_typed` or `_compiled`, on
    one line): the call's own text from the head's last name component up to `hbyte`, the PREFIX the plain proof's mapped call
    must carry verbatim (so composite arguments, `(by omega)` or `⟨…⟩`, are matched as text, never counted)."""
    pos = {}
    for h in hard_stems:
        for mm in re.finditer(r"(?:[A-Za-z0-9_']+\.)*([A-Za-z0-9_']+_(?:noFaultP|value_typed|compiled)) ([^\n]*?) hbyte\b", read(h)):
            pre = mm.group(1) + ' ' + mm.group(2)
            pos.setdefault(mm.group(1), set()).add(pre)
    return pos


def apply(text, m, pos):
    toks = TOK.findall(text)
    out = [m.get(t, t) for t in toks]
    # insert hbyte: a head (its last dotted component) in pos, then pos[head] whitespace-free argument tokens
    res, i, added = [], 0, 0
    # work on the TEXT to keep its spacing: rebuild by re.sub per head
    s = text
    for x, y in sorted(m.items(), key=lambda kv: -len(kv[0])):
        s = re.sub(r"(?<![A-Za-z0-9_'.Ͱ-Ͽ₀-₟])" + re.escape(x) + r"(?![A-Za-z0-9_'.Ͱ-Ͽ₀-₟])", lambda _: y, s)
    for head, pres in pos.items():
        ns = {len(args_of(p, len(head))[0]) for p in pres}
        if len(ns) != 1:
            die('%s passes hbyte after %s top-level arguments' % (head, sorted(ns)))
        n = ns.pop()
        for mm in reversed(list(re.finditer(r"(?<![A-Za-z0-9_'])(?:[A-Za-z0-9_']+\.)*" + re.escape(head) + r"(?=[ \n])", s))):
            args, end = args_of(s, mm.end(), n)
            if len(args) < n:
                continue
            hard = args_of(sorted(pres)[0], len(head))[0]
            for a, b in zip(args, hard):
                if ' '.join(a.split()) != ' '.join(b.split()):
                    print('   %s: argument %r where the hardened call has %r (position kept)' % (head, ' '.join(a.split())[:60], b))
            s = s[:end] + ' hbyte' + s[end:]
            added += 1
    return s, added


OPEN, CLOSE = '([⟨{', ')]⟩}'


def args_of(s, i, limit=None):
    """Top-level arguments of an application whose head ends at s[i]: identifiers/literals, or balanced (…) […] ⟨…⟩ {…} groups,
    separated by spaces or newlines; stops at a closing bracket, `)` of the enclosing group, or after LIMIT arguments.
    Returns (the arguments' texts, the index just past the last one)."""
    args, end = [], i
    while limit is None or len(args) < limit:
        j = i
        while j < len(s) and s[j] in ' \n':
            j += 1
        if j >= len(s) or s[j] in CLOSE or s[j] in ',;':
            break
        if s[j] in OPEN:
            depth, k = 0, j
            while k < len(s):
                if s[k] in OPEN:
                    depth += 1
                elif s[k] in CLOSE:
                    depth -= 1
                    if depth == 0:
                        break
                k += 1
            k += 1
        else:
            k = j
            while k < len(s) and (s[k].isalnum() or s[k] in "_'.₀₁₂₃₄₅₆₇₈₉" or 'Ͱ' <= s[k] <= 'Ͽ'):
                k += 1
            if k == j:
                break
        args.append(s[j:k])
        i = end = k
    return args, end


def main(argv):
    out = ['/-\n  GENERATED by tools/mk_x86_of_gen_j.py (STATUS-vir row 754, PREDICTIONS-HARDENED-GJ-1). Do not edit; regenerate.\n'
           '  The HARDENED crc32_x86j, strlcpy_x86j and unesc_x86j re-derived from G (`S3.B.G.compile_x86_noovf`), as X86GenCS and\n'
           '  X86Gen re-derive their plain twins: each statement copied byte for byte from its hardened file (only the name changes, to\n'
           '  `…_of_gen`), each proof the plain `_of_gen` proof under the plain→hardened token map aligned from the files, with `hbyte`\n'
           '  passed where the hardened calls take it. HARDENED-CENSUS (row 752): these three were on the composition route alone.\n-/\n'
           'import Brownfield.S2B.X86Gen\nimport Brownfield.S2B.X86Cvj\nimport Brownfield.S2B.X86Svj\nimport Brownfield.S2B.X86Uj\n\n'
           'namespace Brownfield.S2BX\n']
    names = []
    for name, ps, hs, gfile in PROGS:
        m = token_map(ps, hs)
        pos = hbyte_positions(hs)
        hname = name + 'j'
        _, _, st = statement(''.join(read(h) for h in hs[:1]), hname)
        proof, opens = proof_and_opens(read(gfile), name + '_of_gen')
        newp, added = apply(proof, m, pos)
        newo = [apply(o, m, {})[0] for o in opens]
        print('%s: %d token pairs from %s; hbyte heads %s; %d inserted' % (hname, len(m), ', '.join(hs), pos, added))
        for x in sorted(set(TOK.findall(proof))):
            if x in m:
                print('   %s -> %s' % (x, m[x]))
        # stale check: an identifier of the new proof present in the plain pair but absent from the hardened pair
        plain_ids = set(TOK.findall(''.join(read(p) for p in ps)))
        hard_ids = set(TOK.findall(''.join(read(h) for h in hs)))
        stale = sorted(t for t in set(TOK.findall(newp)) if IDENT.match(t) and t in plain_ids and t not in hard_ids)
        if stale:
            die('%s: plain names survive in the proof: %s' % (hname, stale))
        # round trip: names mapped back, hbyte removed, equals the plain proof token for token
        inv = {}
        for x, y in m.items():
            inv.setdefault(y, x)
        back = [inv.get(t, t) for t in TOK.findall(newp) if t != 'hbyte']
        if back != TOK.findall(proof):
            die('%s: the proof does not map back to the plain one' % hname)
        want = sum(1 for t in TOK.findall(newp) if t.endswith(('_noFaultP', '_value_typed')))
        if added != want:
            die('%s: %d hbyte inserted, %d noFaultP/value_typed calls in the proof' % (hname, added, want))
        gname = hname + '_of_gen'
        names.append(gname)
        out.append('\nsection\n' + '\n'.join(newo) + '\n\n/-- %s\'s statement, byte for byte, from G at the hardened instance and ONE rewrite '
                   '(the value), as `%s_of_gen`. -/\n' % (hname, name))
        out.append(st.replace('theorem %s (' % hname, 'theorem %s (' % gname, 1) + '\n' + newp + '\n\nend\n')
    out.append('\nend Brownfield.S2BX\n\n' + ''.join('#print axioms Brownfield.S2BX.%s\n' % n for n in names))
    text = ''.join(out)
    for name, ps, hs, gfile in PROGS:
        hname = name + 'j'
        got = statement(text, hname + '_of_gen')[2].replace('theorem %s_of_gen (' % hname, 'theorem %s (' % hname, 1)
        if got != statement(read(hs[0]), hname)[2]:
            die('%s\'s statement differs from its hardened source' % hname)
    wit = witnesses()
    dry = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    for dst, t in (((dry + '/X86GenCSj.lean') if dry else os.path.join(S2B, 'X86GenCSj.lean'), text),
                   ((dry + '/X86WitGenj.lean') if dry else os.path.join(S2B, 'X86WitGenj.lean'), wit)):
        with open(dst, 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines)' % (dst, t.count('\n')))
    print('statements IDENTICAL to their hardened sources; each example is its witness\'s, the name changed')
    return 0


WITS = [('X86WitCrj', 'crc32_x86j'), ('X86WitSvj', 'strlcpy_x86j'), ('X86WitUnj', 'unesc_x86j')]


def witnesses():
    """X86WitGenj: each hardened witness's library `example` of its x86j theorem, the name changed to `…_of_gen` and nothing
    else, in a section carrying that witness file's top-level opens (namespace S2BXJ, as the witnesses)."""
    out = ['/-\n  GENERATED by tools/mk_x86_of_gen_j.py (STATUS-vir row 754, PREDICTIONS-HARDENED-GJ-1). Do not edit; regenerate.\n'
           '  The three hardened `_of_gen` theorems (X86GenCSj) applied at their witnesses\' closed arguments: each `example` is the\n'
           '  hardened witness file\'s own `example` of the composition theorem, only the name changed (the statements are equal).\n-/\n'
           'import Brownfield.S2B.X86GenCSj\n' + ''.join('import Brownfield.S2B.%s\n' % w for w, _ in WITS) +
           '\nnamespace Brownfield.S2BXJ\n']
    for w, name in WITS:
        lines = read(w).split('\n')
        ns = next(i for i, l in enumerate(lines) if l.startswith('namespace '))
        first = next(i for i in range(ns + 1, len(lines)) if lines[i] and not lines[i].startswith('open '))
        opens = [l for l in lines[ns + 1:first] if l.startswith('open ')]
        ex = [i for i, l in enumerate(lines) if l.startswith('example := %s ' % name)]
        if len(ex) != 1:
            die('%s: `example := %s ` on %d lines' % (w, name, len(ex)))
        k = ex[0]
        while k < len(lines) and lines[k].strip():
            k += 1
        block = '\n'.join(lines[ex[0]:k])
        new = block.replace('example := %s ' % name, 'example := %s_of_gen ' % name, 1)
        if new.replace('%s_of_gen ' % name, '%s ' % name, 1) != block:
            die('%s: the example changed beyond its name' % w)
        out.append('\nsection\n' + '\n'.join(opens) + '\n\n-- %s\'s example of `%s`, at `%s_of_gen`\n' % (w, name, name) + new + '\n\nend\n')
    out.append('\nend Brownfield.S2BXJ\n')
    return ''.join(out)


if __name__ == '__main__':
    sys.exit(main(sys.argv))
