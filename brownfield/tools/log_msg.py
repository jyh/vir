#!/usr/bin/env python3
"""log_msg.py — STATUS-vir row 858: print the message a build log carries at ONE source site, whole, and count needles in it.

usage: python3 -I tools/log_msg.py LOG FILE:LINE [NEEDLE ...]

A Lean message in a saltbuild log starts with a line `<severity>: <FILE>:<LINE>:<COL>: …` (severity info, warning or error)
and runs to the line before the next line that starts a message (`info: `, `warning: `, `error: `) or the build's own trailer
(`saltbuild `, `logged-build: `, `✔ `, `⚠ `, `✖ `, `Build completed`, `Built `). FILE is matched as a suffix of the logged path.
It prints the number of messages found at the site, then each message, then for each NEEDLE its count (fixed string) over
those messages. rc 0 when exactly one message is at the site, rc 1 otherwise (zero or several: read them, do not count).
LIMITS: a message whose text itself contains a line starting with one of the markers above is cut there.
"""
import re
import sys

START = re.compile(r'^(info|warning|error): (\S+?):(\d+):(\d+): ')
TRAIL = ('info: ', 'warning: ', 'error: ', 'saltbuild ', 'logged-build: ', '✔ ', '⚠ ', '✖ ', 'Build completed', 'Built ')


def messages(lines, path, line):
    out, cur = [], None
    for l in lines:
        if l.startswith(TRAIL):
            if cur is not None:
                out.append(''.join(cur))
                cur = None
            m = START.match(l)
            if m and m.group(2).endswith(path) and int(m.group(3)) == line:
                cur = [l]
        elif cur is not None:
            cur.append(l)
    if cur is not None:
        out.append(''.join(cur))
    return out


def main(argv):
    if len(argv) < 3 or ':' not in argv[2]:
        print(__doc__)
        return 2
    path, line = argv[2].rsplit(':', 1)
    lines = open(argv[1], encoding='utf-8', errors='replace').readlines()
    ms = messages(lines, path, int(line))
    print('messages at %s:%s: %d' % (path, line, len(ms)))
    for m in ms:
        print(m, end='' if m.endswith('\n') else '\n')
    for n in argv[3:]:
        print('needle %r: %d' % (n, sum(m.count(n) for m in ms)))
    return 0 if len(ms) == 1 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
