# PREDICTIONS-CJSON-SPEC: what cJSON_Minify v1.7.10 leaves in its buffer, as a function (row 919, stage SPEC)

Written 2026-12-21 by the 315th vir head, on local branch `brownfield-cjson`. The row is bounded: SPEC, 0A and R of PRICE-CJSON, 6 to 8 builds, then a stop and a new price.
**This part is pinned before the mirror is run on anything.** The Lean definition is pinned in Addendum 1, after the mirror's score.

## The mirror (`tools/cjson_spec.py`)
One pass over the bytes, one step for each, in six modes. It gives the bytes that are kept, or None where a string literal or a block comment is not closed. Two things in it are not what a
reader of the JSON format would write down, and are the C's:
- `/*/` is a whole comment: the C looks for `*/` from the slash of `/*` on, so the opening star can close it.
- A backslash inside a string keeps the byte behind it, whatever it is. If that byte is the NUL, the C copies it and goes on behind the buffer.

The buffer after the call has len(s) + 1 bytes: the kept bytes, a NUL, and behind it what was there before. The C works in place and does not clear the rest.

## The two native tables
- `object-NEXT887/diff888/cjson.native.txt` (row 888): all 11,111 strings of at most 4 bytes over a 10-byte alphabet.
- `object-NEXT887/spec919/long.native.txt`, made by `cjson_spec.py native` before the mirror is compared with it: each of the 255 bytes alone, each inside a string, nine strings by name, and
  1,500 of 5 to 40 bytes put together from pieces. The C is the text of v1.7.10 (`obj/cjson_minify_v1710.c`), clang -O0 with ASan, a heap region of len(s) + 1 bytes.

## Predictions
| id | prediction |
|---|---|
| CS1 | On row 888's table the mirror is the C on 11,111 of 11,111: 7,671 buffers equal byte for byte, and None on the 3,440 where the C reads behind its buffer. |
| CS2 | On the new table it is the C on every input, both outcomes occur, and no input makes the C write behind the buffer or hang. |
| CS3 | Six wrong mirrors each differ on both tables, and only where the script says they may: M1 on inputs with `/*/`; M2 on inputs with a quote and a backslash; M3 on inputs with a carriage return; M4 on exactly the inputs where the C reads the first byte behind the buffer (3,189 in row 888's table); M5 on exactly those where it reads the second (251); M6 only where something was dropped. |

## What would show it wrong
An input on which the mirror and the C differ is a finding about the mirror: the table wins, and the difference is written down before the mirror is changed.

## What this stage does not say
Nothing about T's term or the compiler: row 911 compared T's term with the same table by T's own interpreter. Nothing about v1.7.11 or later. The claim that None is the C's fault holds for a buffer of exactly
len(s) + 1 bytes; in a longer one the same reads stay inside, and what they find there is not a function of the string.

## Addendum 1 (2026-12-21, the 315th head; after the mirror's score, before the Lean below is built): the Lean definition
**CS1 to CS3 HOLD, at the first run** (`cjson_spec.py check`): the mirror is the C on 11,111 of 11,111 (7,671 kept, 3,440 not closed) and on 2,013 of 2,013 (1,646 and 367); each wrong mirror
differs on both tables and on no input outside its own, M4 on 3,189 and 184, M5 on 251 and 183, all of those with that read.

`Brownfield/CjsonSpec.lean`, written by `cjson_spec.py lean`: `mini`, by recursion on the list with the mode as its second argument, so that the kernel can run it; `minify`, `region`, `buffer`; 16
examples, each an input of the two tables with the C's own buffer on the right (3 are `none`); and two theorems that the later stages need, `mini_length` (from any place on, no more is kept than is
read, so the write index never passes the read index) and `region_length`. It imports nothing.
- **CS4.** bf-1368, `./logged-build.sh bf-1368 Brownfield.CjsonSpec`: `saltbuild EXIT=0`, 0 errors, and both theorems on propext, Classical.choice and Quot.sound at most.
- **CS5 (it can fail).** bf-1369, `attempts/CjsonSpecRed.lean`, the same file with the last byte behind the new NUL of `{"a" : 1}` one less: `saltbuild EXIT=1` with exactly one error, at 87:111,
  "`decide` proved that the proposition … is false".
- **CS6.** Both files come out byte-equal when they are generated again; within 4 builds.
