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


if __name__ == '__main__':
    main()
