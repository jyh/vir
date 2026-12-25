# STATUS-vir row 525: is there a real encoder length to use instead of ilen 15? — a survey (no build)

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. It reads x86lean at s3's pin 6f85116 (the package dir
brownfield builds against).

## What is read
- **x86lean has no encoder and no length function.** No `def` in X86/*.lean encodes an `Op` to bytes or computes a length.
- **The length is a datum, on purpose.** `structure Instr` (X86/Syntax.lean:2598) is `op : Op` plus `len : Nat`, documented as
  "Encoded length in bytes, from the decoder (XED)". The module header (X86/Syntax.lean:18–23) states why: the encoded length is
  on the instruction because RIP-relative addressing and branch targets need it, and "`Instr.len` being a datum rather than a
  computed property is precisely the decode-trust boundary: a wrong length is a wrong model and no theorem here can" catch it.
- **S3 already treats it that way.** S3-E makes `ilen : Op → Nat` a parameter of the lowering. `blen0` fixes only the rel32
  branch forms (jcc 6, jmp/call rel 5, ret 1). Every theorem from `compile_x86_proved` down holds for ANY `ilen` with
  `1 ≤ ilen o`.

## What follows
- **"x86lean's real encoder length" does not exist to plug in.** Choosing `ilen` is choosing an encoding, and its trust sits
  outside x86lean, with XED (or an assembler) that emits the bytes.
- ilen 15 stays. It is a padded encoding that satisfies S3-E's premise. The byte layout it proves about is a valid layout of the
  program at 15 bytes per non-branch op. It is not the layout an assembler would choose.
- A real-length row would need an external length oracle for the op forms S3 emits: a table from XED, checked differentially,
  as x86lean checks its semantics. That is a design question for x86lean's owner (paris), not a proof step for vir. evidence's
  expectation (READ-521B) would then apply: with operand-dependent lengths, the free-a size list is not constant, and the
  `sizes_u` route would not carry over.

## Disposition
Row 525 is closed as SURVEYED. No predictions file: nothing is built. If a length oracle is wanted, it is a new row with paris.
