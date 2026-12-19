# RESULTS — a gunzip whose decompressor is the proved program

The predictions are `PREDICTIONS-S4-GUNZIP.md`, pinned at 2dfe1478 before `vgunzip.py` was written. This page scores them.

**In one line:** `s4/vgunzip.py FILE.gz` decompresses a gzip file with the machine code that the proved compiler emits for the proved DEFLATE program,
and on 413 test files, 96,440,780 bytes of output, it gives what `gzip -dc` gives.

**It is not a proved gunzip.** Proved is the DEFLATE program, in the x86 model (`RESULTS-S4-DEFLATE-ROOM.md`). Not proved: that a processor runs the bytes as
the model says, the script, the C file `run.c` that maps the memory, the gzip header, the length check and the CRC-32. The tool prints that after every file.

## How it works
The script reads the header, and hands the DEFLATE stream to `run.c`, which runs the committed machine code on it, after its hash is found to be the
recorded one. The output limit is the length that the file's trailer gives. Then the script checks the length and the CRC-32. It writes the output
only if all agree. It also runs the stream without its last byte. If that is accepted too, the stream ended earlier and something follows it, for example
a second member. Without that check, a file that has the same member twice would pass, and half of its output would be lost.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| GZ1 | every good file comes out equal to `gzip -dc`'s | **HOLDS** | 413 of 413 |
| GZ2 | every bad file is refused, with no output, and the message names the part that refused | **HOLDS** | 75 of 75: 11 named ones and 64 flipped bits |
| GZ3 | of 64 flipped bits in the stream, the program rejects fewer than half; the CRC catches all the others | **FALSE** in its second half | the program 19, the length check 18, the CRC 27 |
| GZ4 | `gzip -dc` fails on every bad file but the one with a zero byte after it | **FALSE** | this Mac's `gzip` also accepts the reserved flag, and it accepts two members, which are no error in a gzip file; on the zero byte it exits 2, a warning |

## The controls
- **GY1.** With one byte of the machine code changed, the tool refuses to run it: HOLDS.
- **GY2.** Run with the hash check off (`--image`), the changed code fails on 3 of 3 files tried: HOLDS.

## Speed
Under Rosetta 2, 1,000,000 bytes of text come out in 0.2 seconds. One measurement, not a benchmark.

## Limits
- **One member only.** A gzip file may have several, and `gzip` accepts them. This tool refuses them. When the second member is the shorter one, the message says that the
  program refused the stream, because the output limit comes from the last trailer.
- Memory is 8 bytes for each byte of input and of output.
- The header's CRC-16 is skipped. A file above 4 GiB is refused or fails its checks.
- A bad file was made by one change at a time, from one good file.
- No non-author read yet.

**Run it again:** `python3 s4/vgunzip_test.py WORK`, about 20 seconds, on a Mac with Rosetta 2 or on x86-64.
