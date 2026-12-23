#!/usr/bin/env python3
"""STATUS-vir row 862 H1 whole (PREDICTIONS-TRIPLEH-H1): generate H1's two red controls from Brownfield/TripleH.lean, one per
NEW SHAPE H1 adds (the probe's red already covers a forward rule's halting premise).

  back   attempts/TripleHRedBack.lean   `step_backH` WITHOUT its determinism premise (3 lines): the binder is dropped, the step
         case's `obtain rfl := hdet _ _ h1` becomes `skip`, and `jump_congrH` stops passing `det_app`. The step case then holds
         a run from an UNKNOWN successor, so `exact ⟨a, σ', hrest⟩` cannot close the goal about e′.
  macro  attempts/TripleHRedMacro.lean  `vstepVJH` names the PLAIN `Brownfield.SJ.letIteT_rule` (1 line): the alternative then
         cannot fit a `TripleH` goal, `vrunVJH` makes no step on the witness, and `exact witness_ret` meets the unstepped term.

Each needle must occur exactly once, exactly the planned number of lines may differ (counted by a line diff of the output
against the source), and the output is opened 'x' (never over an existing file). Prints each changed line, and the predicted
error site as `line:col` (col 0-based in code points, Lean's convention) from the GENERATED text.

usage: python3 -I tools/mk_tripleh_h1_reds.py         (writes both; refuses if either exists)
       python3 -I tools/mk_tripleh_h1_reds.py --dry   (prints only)
"""
import os
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(HERE, 'Brownfield', 'TripleH.lean')

REDS = {
    'back': ('attempts/TripleHRedBack.lean', [
        ("    (hdet : ∀ σ c, Step₂ (e, σ) c → c = (e', σ)) (h : TripleH P e Q) : TripleH P e' Q := by",
         "    (h : TripleH P e Q) : TripleH P e' Q := by"),
        ('    obtain rfl := hdet _ _ h1', '    skip'),
        ("(step_backH (.appFix rfl ha') (det_app (.appFix rfl ha')) h)", "(step_backH (.appFix rfl ha') h)"),
    ], ("    exact ⟨a, σ', hrest⟩", 'hrest')),
    'macro': ('attempts/TripleHRedMacro.lean', [
        ('  | (refine Brownfield.TH.letIteT_ruleH rfl ?_ ?_;', '  | (refine Brownfield.SJ.letIteT_rule rfl ?_ ?_;'),
    ], ('  exact witness_ret', 'witness_ret')),
}


def make(text, edits, site):
    red = text
    for old, new in edits:
        n = red.count(old)
        if n != 1:
            raise SystemExit(f'mk_tripleh_h1_reds: REFUSED: needle occurs {n} times, not 1: {old!r}')
        red = red.replace(old, new)
    a, b = text.split('\n'), red.split('\n')
    if len(a) != len(b):
        raise SystemExit('mk_tripleh_h1_reds: REFUSED: the line count changed')
    diff = [(i + 1, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y]
    if len(diff) != len(edits):
        raise SystemExit(f'mk_tripleh_h1_reds: REFUSED: {len(diff)} lines differ, planned {len(edits)}')
    line_text, tok = site
    hits = [i for i, l in enumerate(b) if l == line_text]
    if len(hits) != 1:
        raise SystemExit(f'mk_tripleh_h1_reds: REFUSED: the site line occurs {len(hits)} times')
    col = b[hits[0]].index(tok)
    return red, diff, (hits[0] + 1, col)


def main(argv):
    dry = '--dry' in argv
    text = open(SRC, encoding='utf-8').read()
    out = {}
    for key, (path, edits, site) in REDS.items():
        red, diff, (ln, col) = make(text, edits, site)
        print(f'[{key}] {path}: {len(diff)} line(s) differ')
        for i, x, y in diff:
            print(f'  {i}: - {x}\n  {i}: + {y}')
        print(f'  predicted site {ln}:{col} (the token {site[1]!r})')
        out[path] = red
    if dry:
        return 0
    for path in out:
        if os.path.exists(os.path.join(HERE, path)):
            raise SystemExit(f'mk_tripleh_h1_reds: REFUSED: {path} exists')
    for path, red in out.items():
        with open(os.path.join(HERE, path), 'x', encoding='utf-8') as f:
            f.write(red)
        print(f'wrote {path}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
