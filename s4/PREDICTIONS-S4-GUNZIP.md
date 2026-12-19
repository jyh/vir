# PREDICTIONS — a gunzip whose decompressor is the proved program

Pinned 2026-12-19, off c062b1f3, before `vgunzip.py` is written. Known before: the committed image, under Rosetta 2, inflates 233,298 bytes to
1,000,000 in 0.22 seconds, and the output is right (one file, one run).

**What it is.** `s4/vgunzip.py FILE.gz` writes the decompressed file. The DEFLATE part runs on `s4/image/deflate.P.bin`, the machine code that S4 checks
against the proved program. Everything around it is ordinary code that nobody proved: the script, the C file that maps the memory (`run.c`), the
gzip header (RFC 1952), the CRC-32 and the length check. The tool says so on every run. **It is not a proved gunzip, and no page may call it that.**

**What it does not do.** A file with more than one member is refused. The header's optional CRC-16 is skipped, not checked. The output length comes from the trailer, so
a file above 4 GiB is refused. It holds 8 bytes of memory for each byte of input and output.

## The test
Positive: every file under `s4/` at c062b1f3 (scripts, pages, tables, logs, machine code), compressed by the system's `gzip` at levels 1, 6 and 9; and
made inputs, compressed by zlib at levels 0, 1, 6 and 9: empty, one byte, 1 MB of zeros, 1 MB of random bytes, 1 MB of text, 20 MB of text. Two headers
are made by hand: one with a file name, one with extra field, name, comment and CRC-16 together. The oracle is `gzip -dc`.
Negative, each from one good file: the magic number wrong, the method wrong, a reserved flag set, the file cut in the header, in the body and in the trailer, one
bit of the CRC flipped, one bit of the length flipped, one bit of the body flipped at 64 places, a second member appended, one zero byte appended.

## Predictions
- **GZ1.** Every positive file comes out equal to `gzip -dc`'s.
- **GZ2.** Every negative file is refused with a nonzero exit and no output file, and the message names the part that refused: the header, the proved program, the CRC or the length.
- **GZ3.** Of the 64 flipped bits in the body, the proved program itself rejects fewer than half. The CRC catches all the others.
- **GZ4.** `gzip -dc` also fails on every negative file but one: the appended zero byte, which `gzip` ignores or only warns of.

## Controls
- **GY1.** One byte of the machine code is changed (the index check that S4's SR6 uses): the tool refuses to run it, because the image's hash is not the recorded one.
- **GY2.** The same, with the hash check off: at least one positive file fails.
