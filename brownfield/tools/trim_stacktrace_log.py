#!/usr/bin/env python3
"""trim_stacktrace_log.py — STATUS-vir row 799: trim a build log whose interpreter stack trace is too large to commit.

Keeps every line up to and including the 'interpreter stacktrace:' line, the first KEEP frame lines, ONE marker line, and every
line after the last frame line (the #eval output, `saltbuild EXIT=`, the wrapper's end stamp). The marker states the original's
byte size and sha256, the number of frame lines removed, and the count of each frame symbol across ALL frames, so the trimmed log
still says what the trace held. Refuses (exit 1) unless exactly one 'interpreter stacktrace:' line exists and the original holds
exactly one `saltbuild EXIT=` line, which the trimmed log must keep.
usage: python3 -I tools/trim_stacktrace_log.py ORIGINAL OUT [KEEP=20]   (OUT opened 'x')"""
import collections
import hashlib
import re
import sys

src, out = sys.argv[1], sys.argv[2]
keep = int(sys.argv[3]) if len(sys.argv) > 3 else 20
raw = open(src, 'rb').read()
lines = raw.decode('utf-8', 'replace').split('\n')
st = [i for i, l in enumerate(lines) if l.strip() == 'interpreter stacktrace:']
if len(st) != 1:
    sys.exit('REFUSED: %d interpreter stacktrace lines' % len(st))
ex = [l for l in lines if l.startswith('saltbuild EXIT=')]
if len(ex) != 1:
    sys.exit('REFUSED: %d saltbuild EXIT lines in the original' % len(ex))
frame = re.compile(r'^#\d+ (.*)$')
i = st[0] + 1
j = i
while j < len(lines) and frame.match(lines[j]):
    j += 1
frames = lines[i:j]
sym = collections.Counter(frame.match(l).group(1) for l in frames)
removed = max(0, len(frames) - keep)
marker = ('[TRIMMED before commit by tools/trim_stacktrace_log.py: %d of %d frame lines removed after the first %d; '
          'original %d bytes, sha256 %s; frame symbols over ALL %d frames: %s]' % (
              removed, len(frames), min(keep, len(frames)), len(raw), hashlib.sha256(raw).hexdigest(), len(frames),
              '; '.join('%d x %s' % (n, s) for s, n in sym.most_common())))
kept = lines[:i] + frames[:keep] + ([marker] if removed else []) + lines[j:]
text = '\n'.join(kept)
if [l for l in kept if l.startswith('saltbuild EXIT=')] != ex:
    sys.exit('REFUSED: the trimmed log does not keep the EXIT line')
open(out, 'x', encoding='utf-8').write(text)
print('kept %d lines of %d; removed %d frames; EXIT line kept: %s' % (len(kept), len(lines), removed, ex[0]))
