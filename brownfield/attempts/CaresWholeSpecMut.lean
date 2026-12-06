/-
  RED for PREDICTIONS-CARES-WHOLE-SPEC WS4: CaresWholeSpec.lean with case 1's RD byte 1 -> 0.
  The VALUE of the whole of c-ares ares_create_query 1.12.0 (the W twin), over the writer's spec `enc`: (return code, *buflenp,
  *bufp's tag, the buffer). The Python mirror it was written from agrees with the native C on every case it was run on
  (cares_native's names and six names around the 255-byte check, x max_udp_size {0, 1280} x rd {0, 1}); each `example`
  below is one of those cases, its right side the native C's own output.
-/
import Brownfield.GreenCaresV2

namespace Brownfield.CWS
open Brownfield.CS (enc encW lab)

/-- A 16-bit field, big-endian (DNS__SET16BIT). -/
def be16 (v : Nat) : List Nat := [v / 256 % 256, v % 256]

/-- The buffer: header (QID; opcode 0 and the RD bit; QDCOUNT 1; ARCOUNT 1 iff max_udp_size ≠ 0), the encoded name, the type
  and class, and the OPT record iff max_udp_size ≠ 0. -/
def qbytes (s : List Nat) (qid rd ty cl udp : Nat) : List Nat :=
  be16 qid ++ [if rd = 0 then 0 else 1, 0] ++ be16 1 ++ be16 0 ++ be16 0 ++ be16 (if udp = 0 then 0 else 1)
    ++ (enc s).1 ++ be16 ty ++ be16 cl ++ (if udp = 0 then [] else [0] ++ be16 41 ++ be16 udp ++ [0, 0, 0, 0, 0, 0])

/-- (return code, *buflenp, *bufp's tag (1 = the buffer, 0 = NULL), the buffer): ARES_EBADNAME (8) when the name does not
  encode or the buffer is longer than 255 + 12 + 4 (+ 11 with max_udp_size ≠ 0). -/
def query (s : List Nat) (qid rd ty cl udp : Nat) : Int × Nat × Nat × List Nat :=
  if (enc s).2 = true ∧ (qbytes s qid rd ty cl udp).length ≤ 255 + 12 + 4 + (if udp = 0 then 0 else 11)
  then (0, (qbytes s qid rd ty cl udp).length, 1, qbytes s qid rd ty cl udp)
  else (8, 0, 0, [])

-- case 0: name bytes [97], max_udp_size 0, rd 0
example : query [97] 4660 0 1 1 0 = (0, 19, 1, [18, 52, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 0, 0, 1, 0, 1]) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 1: name bytes [97], max_udp_size 1280, rd 1
example : query [97] 4660 1 1 1 1280 = (0, 30, 1, [18, 52, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 97, 0, 0, 1, 0, 1, 0, 0, 41, 5, 0, 0, 0, 0, 0, 0, 0]) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 2: name bytes [46], max_udp_size 0, rd 0
example : query [46] 4660 0 1 1 0 = (0, 17, 1, [18, 52, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 3: name bytes [46], max_udp_size 1280, rd 1
example : query [46] 4660 1 1 1 1280 = (0, 28, 1, [18, 52, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 41, 5, 0, 0, 0, 0, 0, 0, 0]) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 4: name bytes [92, 46], max_udp_size 0, rd 0
example : query [92, 46] 4660 0 1 1 0 = (0, 19, 1, [18, 52, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 46, 0, 0, 1, 0, 1]) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 5: name bytes [92, 46], max_udp_size 1280, rd 1
example : query [92, 46] 4660 1 1 1 1280 = (0, 30, 1, [18, 52, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 46, 0, 0, 1, 0, 1, 0, 0, 41, 5, 0, 0, 0, 0, 0, 0, 0]) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 6: name bytes [97, 46], max_udp_size 0, rd 0
example : query [97, 46] 4660 0 1 1 0 = (0, 19, 1, [18, 52, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 0, 0, 1, 0, 1]) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 7: name bytes [97, 46], max_udp_size 1280, rd 1
example : query [97, 46] 4660 1 1 1 1280 = (0, 30, 1, [18, 52, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 97, 0, 0, 1, 0, 1, 0, 0, 41, 5, 0, 0, 0, 0, 0, 0, 0]) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 8: name bytes [46, 46], max_udp_size 0, rd 0
example : query [46, 46] 4660 0 1 1 0 = (8, 0, 0, []) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 9: name bytes [46, 46], max_udp_size 1280, rd 1
example : query [46, 46] 4660 1 1 1 1280 = (8, 0, 0, []) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 10: name bytes [97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97], max_udp_size 0, rd 0
set_option maxRecDepth 200000 in
example : query [97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97] 4660 0 1 1 0 = (8, 0, 0, []) := by
  simp [query, qbytes, be16, enc, encW, lab]

-- case 11: name bytes [97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97], max_udp_size 1280, rd 1
set_option maxRecDepth 200000 in
example : query [97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97] 4660 1 1 1 1280 = (8, 0, 0, []) := by
  simp [query, qbytes, be16, enc, encW, lab]

end Brownfield.CWS
