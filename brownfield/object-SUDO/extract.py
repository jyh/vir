"""Extract set_cmnd's "set user_args" block (shell mode) from sudo's sudoers.c, mechanically, for STATUS-vir row 541.

usage: python3 -I extract.py <sudoers.c at SUDO_1_9_5p1> <sudoers.c at SUDO_1_9_5p2> <outdir>
Writes unescape.c (the vulnerable loop, CVE-2021-3156) and unescape_fixed.c (the maintainers' fix). Each body is the upstream
lines VERBATIM, with only these declared changes, each made by a rule below and nowhere else:
  D1  the error branches' `sudo_warnx(...)` statement (one or two lines) is dropped and `debug_return_int(NOT_FOUND_ERROR);`
      becomes `return NULL;` (sudo's logging and debug macros are not part of the object);
  D2  the function IS the shell-mode branch: the mode test above the loop and its comment are not copied, and the
      strlcpy-based else branch is not copied;
  D3  sudo's global `user_args` is a local, returned; `n` (used only by the else branch) is not declared.
Refuses (rc 2) if either blob is not the pinned one.

Row 541's NARROWED pair (SURVEY-SUDO's default), from the same loop lines, written beside the above:
  unescape_one.c (p1), unescape_one_fixed.c (p2): `char *unescape_one(char *user_args, size_t size, char *from)`, under
  D1 and D3 as above, and:
  D4  `isspace` is a macro with the C locale's definition, `((c) == ' ' || ((c) >= '\\t' && (c) <= '\\r'))`, in place of
      <ctype.h>; the loop lines that use it are unchanged;
  D5  ONE argument: the av loop's header `for (to = user_args, av = NewArgv + 1; (from = *av); av++) {` becomes
      `to = user_args;` and its closing `}` is not copied; `from` is a parameter; the sizing lines and the malloc are not
      copied, so the caller supplies user_args and size (for one argument, lines 958-963 give size = strlen(from) + 1).
  Two MUTANTS of unescape_one_fixed.c, each one of the maintainers' two changes undone, mechanically:
  unescape_one_m1.c  `from[1] != '\\0' &&` deleted from the unescape test (the room checks kept);
  unescape_one_m2.c  both room checks (`if (size - (to - user_args) < 1) {`, its D1 `return NULL;`, its `}`) deleted.

With `--w` (row 816, PREDICTIONS-T-INTAG; the c-ares whole's W twin, extract_cares_whole.py --w), also the W TWINS of the two
whole files, written beside them and never over them: unescape_w.c and unescape_fixed_w.c, the same text under D1-D3, and:
  D4  as above: `#include <ctype.h>` becomes the C locale's isspace macro;
  D7  `size += strlen(*av) + 1;` becomes `{ size_t d7 = 0; while ((*av)[d7]) d7++; size += d7 + 1; }` (strlen as the loop T
      reads, c-ares W4's form). Each anchor is read exactly once, or the run is refused.
"""
import hashlib, pathlib, sys

PIN = {'p1': 'd6eddd000d764c66541da7b24ba530d9c73af145', 'p2': '20f760bc6ef2e41c31634b65ecc83ea15142b8c6'}
SIZING = (958, 963)                     # the same lines at both tags
LOOP = {'p1': (970, 978), 'p2': (971, 991)}


def blob_sha(data):
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def body(lines, lo, hi):
    out, skip_cont = [], False
    for ln in lines[lo - 1:hi]:
        s = ln.strip()
        if skip_cont:                                    # D1: the second line of a two-line sudo_warnx(...)
            skip_cont = not s.endswith(');')
            continue
        if s.startswith('sudo_warnx('):                  # D1
            skip_cont = not s.endswith(');')
            continue
        if s == 'debug_return_int(NOT_FOUND_ERROR);':    # D1
            ln = ln.replace('debug_return_int(NOT_FOUND_ERROR);', 'return NULL;')
        out.append(ln)
    return out


def main():
    p1, p2, outdir = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
    src = {}
    for tag, path in (('p1', p1), ('p2', p2)):
        data = pathlib.Path(path).read_bytes()
        if blob_sha(data) != PIN[tag]:
            print(f'extract: REFUSED, {path} is not blob {PIN[tag]}', file=sys.stderr)
            sys.exit(2)
        src[tag] = data.decode('utf-8').split('\n')
    notice = src['p1'][0:21]                              # the ISC notice, lines 1-21, verbatim
    for tag, name, fn in (('p1', 'unescape.c', 'unescape_args'), ('p2', 'unescape_fixed.c', 'unescape_args_fixed')):
        lines = src[tag]
        text = notice + [
            '',
            f'/* Extracted by extract.py (STATUS-vir row 541) from sudoers.c at SUDO_1_9_5{tag} (blob {PIN[tag]}): set_cmnd\'s',
            f' * "set user_args" block, shell mode, lines {SIZING[0]}-{SIZING[1]} and {LOOP[tag][0]}-{LOOP[tag][1]} verbatim except D1-D3 (see extract.py). */',
            '#include <ctype.h>', '#include <stddef.h>', '#include <stdlib.h>', '#include <string.h>', '',
            'char *', f'{fn}(char **NewArgv)', '{',
            '\t    char *to, *from, **av;', '\t    size_t size;', '\t    char *user_args;', '',
        ] + body(lines, *SIZING) + body(lines, *LOOP[tag]) + ['\t    return user_args;', '}', '']
        (outdir / name).write_text('\n'.join(text), encoding='utf-8')
        print(f'extract: wrote {name} ({len(text)} lines)')
        if '--w' in sys.argv[4:]:   # row 816: the W twin, beside the verbatim file
            wtext = text
            hdr = text[23]   # the header's second line, as written above; it must end with the D1-D3 clause
            if not hdr.endswith(' verbatim except D1-D3 (see extract.py). */'):
                refuse(f'the W header anchor is not the D1-D3 line: {hdr!r}')
            hdr_new = hdr.replace('D1-D3 (see extract.py)', 'D1-D3, D4 and D7 (see extract.py --w)')
            for old, new in ((hdr, hdr_new), (D4_OLD, D4_NEW), (D7_OLD, D7_NEW)):
                if wtext.count(old) != 1:
                    refuse(f'the W anchor {old!r} occurs {wtext.count(old)} times in {name}')
                wtext = [new if ln == old else ln for ln in wtext]
            wname = name.replace('.c', '_w.c')
            (outdir / wname).write_text('\n'.join(wtext), encoding='utf-8')
            print(f'extract: wrote {wname} ({len(wtext)} lines): D4, D7 applied, each anchor read once')
    narrowed ={tag: narrow(body(src[tag], *LOOP[tag])) for tag in ('p1', 'p2')}
    fixed = narrowed['p2']
    m1 = [ln.replace(M1_OLD, M1_NEW) for ln in fixed]
    if sum(ln != f for ln, f in zip(m1, fixed)) != 1:
        refuse('M1 must change exactly one line')
    m2, i = [], 0
    while i < len(fixed):
        if fixed[i].strip() == ROOM:
            if [s.strip() for s in fixed[i + 1:i + 3]] != ['return NULL;', '}']:
                refuse('a room check is not if / return NULL; / }')
            i += 3
            continue
        m2.append(fixed[i])
        i += 1
    if len(fixed) - len(m2) != 6:
        refuse('M2 must delete exactly two room checks (6 lines)')
    for tag, name, what, lines in (
            ('p1', 'unescape_one.c', 'D1, D3-D5', narrowed['p1']),
            ('p2', 'unescape_one_fixed.c', 'D1, D3-D5', fixed),
            ('p2', 'unescape_one_m1.c', "D1, D3-D5, then MUTANT M1: `from[1] != '\\0' &&` deleted", m1),
            ('p2', 'unescape_one_m2.c', 'D1, D3-D5, then MUTANT M2: both room checks deleted', m2)):
        text = notice + [
            '',
            f'/* Extracted by extract.py (STATUS-vir row 541, the narrowed object) from sudoers.c at SUDO_1_9_5{tag} (blob',
            f' * {PIN[tag]}): set_cmnd\'s "set user_args" block, shell mode, lines {LOOP[tag][0]}-{LOOP[tag][1]} verbatim except',
            f' * {what} (see extract.py). */',
            '#include <stddef.h>',
            "#define isspace(c) ((c) == ' ' || ((c) >= '\\t' && (c) <= '\\r'))   /* D4: the C locale's isspace */", '',
            'char *', 'unescape_one(char *user_args, size_t size, char *from)', '{',
            '\t    char *to;', '',
        ] + lines + ['\t    return user_args;', '}', '']
        (outdir / name).write_text('\n'.join(text), encoding='utf-8')
        print(f'extract: wrote {name} ({len(text)} lines)')


D4_OLD = '#include <ctype.h>'
D4_NEW = "#define isspace(c) ((c) == ' ' || ((c) >= '\\t' && (c) <= '\\r'))   /* D4: the C locale's isspace */"
D7_OLD = '\t\tsize += strlen(*av) + 1;'
D7_NEW = '\t\t{ size_t d7 = 0; while ((*av)[d7]) d7++; size += d7 + 1; }   /* D7: strlen(*av) */'
HEADER = '\t\tfor (to = user_args, av = NewArgv + 1; (from = *av); av++) {'
TERM = "\t\t*--to = '\\0';"
ROOM = 'if (size - (to - user_args) < 1) {'
M1_OLD, M1_NEW = "if (from[0] == '\\\\' && from[1] != '\\0' &&", "if (from[0] == '\\\\' &&"


def refuse(why):
    print(f'extract: REFUSED, {why}', file=sys.stderr)
    sys.exit(3)


def narrow(lines):
    """D5: the av loop's header becomes `to = user_args;`, and its closing brace (the line just above TERM) is dropped."""
    if lines[0] != HEADER or lines[-1] != TERM or lines[-2] != '\t\t}':
        refuse('the loop lines are not header ... } / *--to as pinned')
    return ['\t\tto = user_args;'] + lines[1:-2] + [lines[-1]]


if __name__ == '__main__':
    main()
