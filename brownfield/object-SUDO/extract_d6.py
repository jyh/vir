"""Extract sudo's set_cmnd loop over SEVERAL arguments, packed in one region (D6), for STATUS-vir row 548 (SURVEY-SUDO-D6).

usage: python3 -I extract_d6.py <sudoers.c at SUDO_1_9_5p1> <sudoers.c at SUDO_1_9_5p2> <outdir>
Loads extract.py by path (its blob pins, its LOOP lines, its verbatim `body` reader and its D1/D3/D4 forms), and writes
unescape_packed.c (p1) and unescape_packed_fixed.c (p2):
`char *unescape_packed(char *user_args, size_t size, char *from, size_t k)`. The loop lines are verbatim except D1 (as
extract.py), D4 (isspace as the C locale's macro), and:
  D6  k ARGUMENTS PACKED in from, each with its NUL, back to back: the av loop's header
      `for (to = user_args, av = NewArgv + 1; (from = *av); av++) {` becomes `for (to = user_args; k != 0; k--, from++) {`;
      the loop's body, its closing `}` and `*--to = '\\0';` are unchanged; the sizing lines and the malloc stay with the caller
      (size = the sum of each argument's length + 1, which is from's whole length when it holds exactly k arguments).
Refuses (rc 2) on an unpinned blob, (rc 3) if the header is not the one line it replaces.
"""
import importlib.util
import pathlib
import sys

here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('extract', here / 'extract.py')
X = importlib.util.module_from_spec(spec)
spec.loader.exec_module(X)

D6_HEADER = '\t\tfor (to = user_args; k != 0; k--, from++) {'


def main():
    p1, p2, outdir = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
    src = {}
    for tag, path in (('p1', p1), ('p2', p2)):
        data = pathlib.Path(path).read_bytes()
        if X.blob_sha(data) != X.PIN[tag]:
            print(f'extract_d6: REFUSED, {path} is not blob {X.PIN[tag]}', file=sys.stderr)
            sys.exit(2)
        src[tag] = data.decode('utf-8').split('\n')
    notice = src['p1'][0:21]
    for tag, name in (('p1', 'unescape_packed.c'), ('p2', 'unescape_packed_fixed.c')):
        lines = X.body(src[tag], *X.LOOP[tag])
        if lines[0] != X.HEADER or lines[-1] != X.TERM:
            print('extract_d6: REFUSED, the loop lines are not header ... *--to as pinned', file=sys.stderr)
            sys.exit(3)
        lines = [D6_HEADER] + lines[1:]
        text = notice + [
            '',
            f'/* Extracted by extract_d6.py (STATUS-vir row 548, D6) from sudoers.c at SUDO_1_9_5{tag} (blob',
            f' * {X.PIN[tag]}): set_cmnd\'s "set user_args" block, shell mode, lines {X.LOOP[tag][0]}-{X.LOOP[tag][1]} verbatim',
            ' * except D1, D4 and D6 (see extract.py and extract_d6.py). */',
            '#include <stddef.h>',
            "#define isspace(c) ((c) == ' ' || ((c) >= '\\t' && (c) <= '\\r'))   /* D4: the C locale's isspace */", '',
            'char *', 'unescape_packed(char *user_args, size_t size, char *from, size_t k)', '{',
            '\t    char *to;', '',
        ] + lines + ['\t    return user_args;', '}', '']
        (outdir / name).write_text('\n'.join(text), encoding='utf-8')
        print(f'extract_d6: wrote {name} ({len(text)} lines)')


if __name__ == '__main__':
    main()
