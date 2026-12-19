#!/usr/bin/env python3
"""reds_deflate_cover.py WORK: can cover_deflate.py's comparisons fail? WORK is the directory of a green s4-deflate-cover.sh run. In copies of it:
  R0  nothing changed                                                          ok
  R1  one byte of one output of the Lean source                                that run, and only it, disagrees with the Lean source
  R2  one verdict of the Lean source: a rejected stream is accepted            that run, and only it
  R3  zlib accepts one rejected stream                                         that stream, and only it, disagrees with zlib
  R4  one direction in the committed jump table                                the table differs
  R5  one stub marks `taken` where the jump is not taken                       the table differs
  R6  one place in the jump table (only the step `listing` can see that)       the listing has other jumps
Exit 0 iff each ends as said."""
import os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))
work = os.path.abspath(sys.argv[1])


def edit(path, a, b, count=1):
    t = open(path, 'rb').read()
    assert t.count(a) == count, (path, a, t.count(a))
    open(path, 'wb').write(t.replace(a, b))


def red(x):
    name, step, plant, want = x
    with tempfile.TemporaryDirectory() as d:
        shutil.copytree(here, f'{d}/s4', ignore=shutil.ignore_patterns('logs', 'out', '__pycache__', '*.lean'))
        os.symlink(f'{here}/../deflate', f'{d}/deflate')
        w = f'{d}/w'
        os.makedirs(w)
        for f in ('run', 'cover', 'zinflate', 'lean.tsv', 'listing.tsv'):
            shutil.copy(f'{work}/{f}', w)
        shutil.copytree(f'{work}/lean.tsv.d', f'{w}/lean.tsv.d')
        plant(d, w)
        r = subprocess.run([sys.executable, f'{d}/s4/cover_deflate.py', w, step], capture_output=True, text=True)
        ok = (r.returncode == 0) == (name == 'R0') and all(s in r.stdout for s in want)
        print(f'REDS-COVER {name}', 'as said' if ok else f'NOT AS SAID: rc {r.returncode}\n{r.stdout[-1500:]}{r.stderr[-800:]}', flush=True)
        return ok


def byte(d, w):
    f = f'{w}/lean.tsv.d/v-12.0.bin'
    b = bytearray(open(f, 'rb').read())
    b[5] ^= 1
    open(f, 'wb').write(b)


def zlib(d, w):
    os.rename(f'{w}/zinflate', f'{w}/zinflate.real')
    open(f'{w}/zinflate', 'w').write(f'#!/bin/bash\ncase "$1" in */f-7.bin) printf x > "$2"; echo "ACCEPT 1";; *) exec "{w}/zinflate.real" "$@";; esac\n')
    os.chmod(f'{w}/zinflate', 0o755)


REDS = [
    ('R0', 'second', lambda d, w: None, ['177 of 177 as zlib', 'run): 354 of 354', 'is the committed one']),
    ('R1', 'second', byte, ["run): 353 of 354 ('v-12', '0')", '177 of 177 as zlib']),
    ('R2', 'second', lambda d, w: edit(f'{w}/lean.tsv', b'f-3\t0\terror\tdistance too far back', b'f-3\t0\tok\t4'), ["run): 353 of 354 ('f-3', '0')", '177 of 177 as zlib']),
    ('R3', 'second', zlib, ['176 of 177 as zlib (with the output limit) f-7', 'run): 354 of 354']),
    ('R4', 'jumps', lambda d, w: edit(f'{d}/s4/S4-DEFLATE-JUMPS.tsv', b'\tif\tn\tn\tn\n', b'\tif\tn\tb\tn\n'), ['S4-DEFLATE-JUMPS.tsv DIFFERS']),
    ('R5', 'jumps', lambda d, w: edit(f'{d}/s4/cover_deflate.py', b'mark(2 * k, s + 6)', b'mark(2 * k + (k == 900), s + 6)'), ['S4-DEFLATE-JUMPS.tsv DIFFERS']),
    ('R6', 'listing', lambda d, w: edit(f'{d}/s4/S4-DEFLATE-JUMPS.tsv', b'\n8159\t', b'\n8158\t'), ['NOT those of the jump table']),
]
with ThreadPoolExecutor(3) as e:
    good = all(list(e.map(red, REDS)))
print('REDS-COVER-END', 'ok' if good else 'NOT OK')
sys.exit(0 if good else 1)
