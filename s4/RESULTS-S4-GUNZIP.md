# RESULTS — a gunzip whose decompressor is the proved program

The predictions are `PREDICTIONS-S4-GUNZIP.md`, pinned at 2dfe1478 before `vgunzip.py` was written. This page scores them.

**In one line:** `s4/vgunzip.py FILE.gz` decompresses a gzip file with the machine code that the proved compiler emits for the proved DEFLATE program,
and on 413 test files, 96,440,780 bytes of output, it gives what `gzip -dc` gives.

**It is not a proved gunzip.** Proved is the DEFLATE program, in the x86 model (`RESULTS-S4-DEFLATE-ROOM.md`). Not proved: that a processor runs the bytes as
the model says, the script, the C file `run.c` that maps the memory, the gzip header, the length check and the CRC-32. The tool prints that on standard error after every
file that it writes.

## How it works
The script reads the header, and hands the DEFLATE stream to `run.c`, which runs the committed machine code on it, after its hash is found to be the
recorded one. The output limit is the length that the file's trailer gives. Then the script checks the length and the CRC-32. It writes the output
only if all agree. It also runs the stream without its last byte. If that is accepted too, the stream ended earlier and something follows it, for example
a second member. Without that check, a file that has the same member twice would pass, and half of its output would be lost. If that second run is stopped, by a
time limit or a signal, the file is refused.

A write that fails is exit 1. An output file is then not there at all. With `-c` the first bytes may already have gone to standard output, so look at the exit status.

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

## What the non-author read found, at 4255681e
**The tool could exit 0 with half of the output.** The check for data after the stream refused a file only when its run ended in DONE. If that run was killed, or went past
its time limit, the tool took the answer as "nothing follows". The reader killed it, and 20,000,000 of 40,000,000 bytes came out with exit 0. Now every end but REJECT is a refusal.
Two smaller faults went with it: a write that failed left part of the output, and the test never ran the tool as a command. Three controls are new. Each was
driven red, GY3 and GY5 on the tool as it was, GY4 on a copy that exits 0 when it refuses:
- **GY3.** A second member, with that run ending in TIMEOUT, DIED9 or EXIT3: refused, 3 of 3.
- **GY4.** As a command, in a folder of its own: 75 of 75 bad files give exit 1 and leave nothing, and 2 of 2 good files are written.
- **GY5.** A write that fails after 4,096 bytes: exit 1, and nothing is left.

## What the second read found, at efaa400c
The same fault twice more, a write that failed and was not noticed. Each has a control, driven red on the tool as it was and on a copy with only that fault:
- **GY6. With `-c`, part of the output and exit 0.** Python's standard output was used as it is. When the environment sets `PYTHONUNBUFFERED`, it can write a part and
  say nothing: 4,096 of 65,000 bytes came out, with exit 0. Now both ways exit 1, and `-c` gives the right bytes on 2 of 2 good files. No test had run `-c`.
- **GY7. Half of a two-member file accepted.** The input of the run that looks for data after the stream was written without a check. When that one write failed, the run
  got an empty stream, rejected it, and that counted as "nothing follows". Now it is exit 1.

GY4 is stricter too: a refusal must say which part refused, so a crash of the script does not count as one.

## Speed
Under Rosetta 2, 1,000,000 bytes of text come out in 0.2 seconds. One measurement, not a benchmark.

## Limits
- **One member only.** A gzip file may have several, and `gzip` accepts them. This tool refuses them. When the second member is the shorter one, the message says that the
  program refused the stream, because the output limit comes from the last trailer.
- Memory is 8 bytes for each byte of input and of output.
- The header's CRC-16 is skipped. A file above 4 GiB is refused or fails its checks.
- The output file is written beside its place as `OUT.<number>.part` and then linked there. So a volume without hard links (ExFAT) and a name near the file system's limit
  are refused, with exit 1, and a tool that is killed in between leaves the `.part` file.
- A bad file was made by one change at a time, from one good file.
- Read by a non-author at 4255681e and at efaa400c; GY6, GY7 and their corrections are later than both reads.

**Run it again:** `python3 s4/vgunzip_test.py WORK`, about 20 seconds on a Mac with Rosetta 2, and under two minutes on GitHub's x86-64 runner.
