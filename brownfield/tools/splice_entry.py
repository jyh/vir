#!/usr/bin/env python3
"""splice_entry.py FILE NAME FAT ARG=name ... — print the RHS of a proof file's `eX_eq` lemma, derived from T's generated entry.

T's entry `def NAME (ARG_a : Int) … : Code := (.letOp (.m (.ofInt .w64)) [x] (… (.app (.code true NAME_body) STATE)…))` is raised
by `raiseT` to the same text with `tunit` after each letOp's argument list and the dispatcher folded as FAT. This prints that text
with ARG_a renamed as given and the outermost parentheses dropped (stage 1's `eUnescFixed_eq` form), so the lemma is spliced, never
typed. An entry with no parameters (`def NAME  : Code :=`, row 722) is read the same way. Refuses (rc 2) if the entry or its
`.code true` occurrence is not found exactly once."""
import re
import sys


def main(argv):
    f, name, fat = argv[1], argv[2], argv[3]
    ren = dict(a.split('=', 1) for a in argv[4:])
    s = open(f, encoding='utf-8').read()
    # row 722: an entry with NO parameters (a `--cap-var` term whose only input is its cap) is printed `def NAME  : Code :=`, so
    # the parameter list is optional; the two alternatives are exclusive (the character after `def NAME ` is `(` or a space)
    m = re.search(r'^def %s (?:\([^\n]*| ): Code :=\n  (\(.*\))\n' % re.escape(name), s, re.M)
    if not m:
        print('splice_entry: REFUSED, no entry def for %s' % name, file=sys.stderr)
        return 2
    e = m.group(1)
    code = '(.app (.code true %s_body)' % name
    if e.count(code) != 1:
        print('splice_entry: REFUSED, %r occurs %d times' % (code, e.count(code)), file=sys.stderr)
        return 2
    e = e.replace(code, '(.app %s' % fat)
    e = re.sub(r'(\(\.letOp \(\.m \(\.ofInt \.w(?:8|16|32|64)\)\) \[[^\]]*\]) ', r'\1 tunit ', e)
    for k, v in ren.items():
        e = re.sub(r'\bARG_%s\b' % re.escape(k), v, e)
    if 'ARG_' in e:
        print('splice_entry: REFUSED, an ARG_ was not renamed', file=sys.stderr)
        return 2
    assert e.startswith('(') and e.endswith(')')
    print(e[1:-1])
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
