#!/usr/bin/env python3
"""mk_cjson_fast_wit.py: row 1053 (PREDICTIONS-CJSON-X86-FAST-WIT-B): the program after the pass of FieldReads.lean at the
second witness's text, " a", which the function shortens. Two files, each built alone; every copied line is taken from a
built module's file and never retyped.

usage: python3 -I -B tools/mk_cjson_fast_wit.py          (run from brownfield/; writes the two files, each opened 'x')
       python3 -I -B tools/mk_cjson_fast_wit.py --sites  (writes nothing; prints each file's sha256, its lines and its sites)

  attempts/CjsonFastWitB.lean, namespace Brownfield.S2BX.R1053F                                                  GREEN
     out_fast_b         `closed_call` of `cjson_minify_x86_out_fast` from the TEXT of the second witness's call of the old
                        theorem (S2B/X86WitCjB.lean, `cjson_minify_x86_out_runB`)
     out_fast_b_stated  the second witness's stated theorem with the program after the pass in place of `CCj` and `PCj`,
                        proved by that call: the three words at the text read 97, 0, 0
  attempts/CjsonFastWitBReds.lean, namespace Brownfield.S2BX.R1053FR
     out_fast_b         the same command                                                                         GREEN
     stated_K           the stated theorem again                                                                 GREEN (control)
     stated_O           the stated theorem with the OLD buffer, 32, 97, 0, in the out clause                     RED
The context and the program after the pass are the right sides of `hCdef` and `hp` in S2B/FastCj.lean's
`cjson_minify_x86_out_fast`, with `ilen15` for `ilen` and `base0` for `base`, as the second witness's call names them.
Checks (refuse, rc 1): each block is found once; `CCj` is in the stated theorem once and `PCj` three times; the new buffer
is there once and the red's statement differs from the control's; the call's text begins with the old theorem's name and names `ilen15` and `base0` once each; the module has
one `open` line before its first inner namespace.
LIMITS: it does not elaborate anything; whether the command accepts the call and where the red is are the builds' to show."""
import hashlib
import re
import sys

WIT = 'Brownfield/S2B/X86WitCjB.lean'
FAST = 'Brownfield/S2B/FastCj.lean'
GREEN = 'attempts/CjsonFastWitB.lean'
REDS = 'attempts/CjsonFastWitBReds.lean'
CALL_HEAD = 'def cjson_minify_x86_out_runB := '
STATED_HEAD = 'theorem cjson_minify_x86_out_reaches_b_stated :\n'
STATED_END = ' :=\n  cjson_minify_x86_out_reaches_b\n'
FAST_HEAD = 'theorem cjson_minify_x86_out_fast '
NEW_BUF, OLD_BUF = '[97, 0, 0]', '[32, 97, 0]'


class Refused(Exception):
    pass


def once(text, needle, what):
    if text.count(needle) != 1:
        raise Refused('%s: found %d times' % (what, text.count(needle)))
    return text.index(needle)


def swap(text, old, new, n, what):
    if len(re.findall(r'(?<![A-Za-z0-9_.])' + re.escape(old) + r'(?![A-Za-z0-9_])', text)) != n or text.count(old) != n:
        raise Refused('%s: %r is there %d times, not %d' % (what, old, text.count(old), n))
    return text.replace(old, new)


def build():
    wit = open(WIT, encoding='utf-8').read()
    fast = open(FAST, encoding='utf-8').read()
    head = wit[:once(wit, '\nnamespace CjB\n', 'the first inner namespace')]
    opens = [l for l in head.split('\n') if l.startswith('open ')]
    if len(opens) != 1:
        raise Refused('the module has %d open lines before its first inner namespace' % len(opens))
    i = once(wit, CALL_HEAD, 'the call') + len(CALL_HEAD)
    call = wit[i:wit.index('\n\n', i)]
    if not call.startswith('cjson_minify_x86_out p0Z ') or call.count('(ilen := ilen15)') != 1 or call.count('(base := base0)') != 1:
        raise Refused('the call is not the old out theorem at ilen15 and base0')
    i = once(wit, STATED_HEAD, 'the stated theorem') + len(STATED_HEAD)
    stmt = wit[i:i + once(wit[i:], STATED_END, 'the end of the stated theorem')]
    f = fast[once(fast, FAST_HEAD, 'the fast theorem'):]
    side = {}
    for name, var, fn in (('hCdef', 'C', 'S3.ctxOfU'), ('hp', 'p', 'S3.lower3u')):
        m = re.findall(r'^    \(%s : %s = (%s ilen .* base)\)$' % (name, var, re.escape(fn)), f, re.M)
        if not m:
            raise Refused('%s: no such premise in the fast theorem' % name)
        t = m[0]
        if t.count(fn + ' ilen ') != 1 or len(re.findall(r'(?<![A-Za-z0-9_])ilen(?![A-Za-z0-9_])', t)) != 1 or len(re.findall(r'(?<![A-Za-z0-9_])base(?![A-Za-z0-9_])', t)) != 1:
            raise Refused('%s: ilen or base is not there once' % name)
        side[var] = '(' + t.replace(fn + ' ilen ', fn + ' ilen15 ')[:-len(' base')] + ' base0)'
    new = swap(swap(stmt, 'CCj', side['C'], 1, 'the stated theorem'), 'PCj', side['p'], 3, 'the stated theorem')
    once(new, NEW_BUF, 'the new buffer')
    old = new.replace(NEW_BUF, OLD_BUF)
    if old.count(OLD_BUF) != 1 or old == new:
        raise Refused('the old buffer is there %d times, or the red\'s statement is the control\'s' % old.count(OLD_BUF))
    cmd = 'closed_call Brownfield.S2BX.cjson_minify_x86_out_fast as out_fast_b from\n  ' + call + '\n'

    def page(ns, what, body, prints):
        return ('/-\n  row 1053 (PREDICTIONS-CJSON-X86-FAST-WIT-B). GENERATED by tools/mk_cjson_fast_wit.py; do not edit.\n'
                '  ' + what + '\n  This file is not a module of the library; it is built alone.\n-/\n'
                'import Brownfield.ClosedCall\nimport Brownfield.S2B.FastCj\nimport Brownfield.S2B.X86WitCjB\n\n'
                'namespace ' + ns + '\n' + opens[0] + '\nopen Brownfield.CC\n\n' + cmd + '\n' + body + '\nend ' + ns + '\n\n'
                + '\n'.join(p % ns for p in prints) + '\n')

    green = page('Brownfield.S2BX.R1053F',
                 'The program after the pass at the text " a": a closed call of `cjson_minify_x86_out_fast`, and what it says, written out.',
                 '/-- From the machine cpuCjB the program after the pass reaches a done state whose words are the value 0, and there the\n'
                 '    CPU\'s three words at the buffer are 97, 0 and 0. That they were 32, 97 and 0 at the start is `startCjB`, a fact of\n'
                 '    cpuCjB\'s memory and not a clause of this theorem. Of a cell other than these three nothing is said. -/\n'
                 'theorem out_fast_b_stated :\n' + new + ' :=\n  out_fast_b\n',
                 ('#check @%s.out_fast_b', '#print axioms %s.out_fast_b', '#print axioms %s.out_fast_b_stated'))
    reds = page('Brownfield.S2BX.R1053FR',
                'The same call; the stated theorem again (a control); and the stated theorem with the OLD buffer in the out clause (a red).',
                '/-- The control: the stated theorem, by the call. -/\ntheorem stated_K :\n' + new + ' :=\n  out_fast_b\n\n'
                '/-- The red: the three words of the START in the out clause. -/\ntheorem stated_O :\n' + old + ' :=\n  out_fast_b\n',
                ('#print axioms %s.out_fast_b', '#print axioms %s.stated_K', '#print axioms %s.stated_O'))
    return {GREEN: green, REDS: reds}


def sites(path, text):
    lines = text.split('\n')
    out = ['%s: %d lines, sha256 begins %s' % (path, len(lines) - 1, hashlib.sha256(text.encode('utf-8')).hexdigest()[:16])]
    for n, l in enumerate(lines, 1):
        if re.match(r'(closed_call |theorem |  out_fast_b$|#check |#print axioms )', l):
            out.append('  %4d  %s' % (n, l[:110]))
    return '\n'.join(out)


def main(argv):
    try:
        files = build()
    except Refused as e:
        print('mk_cjson_fast_wit: REFUSED, %s' % e)
        return 1
    if '--sites' in argv:
        for p, t in files.items():
            print(sites(p, t))
        return 0
    for p, t in files.items():
        with open(p, 'x', encoding='utf-8') as h:
            h.write(t)
        print('wrote ' + p)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
