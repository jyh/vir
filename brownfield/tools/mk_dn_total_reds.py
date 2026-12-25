#!/usr/bin/env python3
"""STATUS-vir row 862 H3 (PREDICTIONS-TRIPLEH-H3): H3's red controls, one per NEW SHAPE H3 adds, each Brownfield/DnTotal.lean
with exactly ONE line changed. Each red fails on a small comparison, never on a comparison of the two lifted terms (a swap of
e_v2 for e_v1 would unify two large terms; bf-680 measured a whnf timeout on that shape).

  plain   attempts/DnTotalRedPlain.lean   dn_total's proof names the PLAIN `Brownfield.DNV.dn_claim : DnClaim` (partial). The
          statement asks for `TripleH`; `Triple` lacks the halting clause, so the term cannot fit. Shows the total statement
          stands on H2's regenerated proof, not on the partial claim.
  value   attempts/DnTotalRedValue.lean   v2_returns_D3_total states the returned i32 as 0, not −1. FALSE: the post gives the
          spec's value, −1 at D3. The final `rw` leaves `some (… −1) = some (… 0)`, which `rfl` cannot close.
  hang    attempts/DnTotalRedHang.lean    hang_pair_D3's second conjunct loses its `¬`: "v1.1.2 ALSO never stops at D3". FALSE:
          `halts_not_diverges` gives the negation, and `rwa`'s `assumption` cannot use it.

Each needle must occur exactly once, exactly one line differs, and each output is opened 'x' (never over a file).
Prints the predicted error site as `line:col` (col 0-based in code points, Lean's convention) from the GENERATED text.

usage: python3 -I tools/mk_dn_total_reds.py         (writes the three files; refuses if any exists)
       python3 -I tools/mk_dn_total_reds.py --dry   (prints only)
"""
import os
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(HERE, 'Brownfield', 'DnTotal.lean')

# (name, out file, old line, new line, the site line (in the RED text), the site token, the site token's occurrence)
REDS = [
    ('plain', 'DnTotalRedPlain.lean',
     '  dn_claim',
     '  Brownfield.DNV.dn_claim',
     '  Brownfield.DNV.dn_claim', 'Brownfield.DNV.dn_claim'),
    ('value', 'DnTotalRedValue.lean',
     '      a.eval = some (.const (.bits .w32 (BitVec.ofInt 32 (-1)))) := by',
     '      a.eval = some (.const (.bits .w32 (BitVec.ofInt 32 0))) := by',
     '      a.eval = some (.const (.bits .w32 (BitVec.ofInt 32 0))) := by', 'by'),
    ('hang', 'DnTotalRedHang.lean',
     '    ¬ (∀ S, Steps₂ (DNR.eD (DNJ.e_v2 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3,',
     '    (∀ S, Steps₂ (DNR.eD (DNJ.e_v2 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3,',
     '  rwa [STU.union_empty] at h', 'rwa'),
]


def refuse(msg):
    raise SystemExit(f'mk_dn_total_reds: REFUSED: {msg}')


def make(text, old, new, site_line, tok):
    lines = text.split('\n')
    hits = [i for i, l in enumerate(lines) if l == old]
    if len(hits) != 1:
        refuse(f'the needle line occurs {len(hits)} times: {old!r}')
    red_lines = list(lines)
    red_lines[hits[0]] = new
    diff = [(i + 1, x, y) for i, (x, y) in enumerate(zip(lines, red_lines)) if x != y]
    if len(diff) != 1:
        refuse(f'{len(diff)} lines differ, planned 1')
    sites = [i for i, l in enumerate(red_lines) if l == site_line]
    if len(sites) != 1:
        refuse(f'the site line occurs {len(sites)} times: {site_line!r}')
    # the token as a whole word: the LAST occurrence for `by` (the statement's `:= by`), else the first
    s = red_lines[sites[0]]
    col = s.rindex(tok) if tok == 'by' else s.index(tok)
    return '\n'.join(red_lines), diff[0], (sites[0] + 1, col)


def main(argv):
    dry = argv[1:] == ['--dry']
    if argv[1:] not in ([], ['--dry']):
        raise SystemExit(__doc__)
    text = open(SRC, encoding='utf-8').read()
    outs = []
    for name, out, old, new, site_line, tok in REDS:
        red, (ln, a, b), (sl, sc) = make(text, old, new, site_line, tok)
        path = os.path.join(HERE, 'attempts', out)
        outs.append((path, red))
        print(f'{name}: attempts/{out}: line {ln} changed; predicted site {sl}:{sc} (token {tok!r})')
        print(f'  - {a}')
        print(f'  + {b}')
    if dry:
        return 0
    for path, _ in outs:
        if os.path.exists(path):
            refuse(f'{path} exists')
    for path, red in outs:
        with open(path, 'x', encoding='utf-8') as f:
            f.write(red)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
