"""Make the red twin of GKProbe3.lean: every example's answer flipped, each replacement found exactly once."""
import sys

src, dst = sys.argv[1], sys.argv[2]
s = open(src, encoding="utf-8").read()
R = [
    ("example : (-3 : Int) / 2 = -2 ∧", "example : (-3 : Int) / 2 = -1 ∧"),                                   # D0
    ("cdiv (-2) 2 = -1 := by", "cdiv (-2) 2 = 0 := by"),                                                     # D1
    ("(LPG.mk 0 7 0 0 2).g = 4 ∧", "(LPG.mk 0 7 0 0 2).g = 3 ∧"),                                           # D2
    ("okK 1 [kEnt 10000] (kLoop (.slice 0 1) 1) = true", "okK 1 [kEnt 10000] (kLoop (.slice 0 1) 1) = false"),  # K1
    ("refK 1 [kEnt 1] (kLoop (.slice 0 1) 1) = [0]", "refK 1 [kEnt 1] (kLoop (.slice 0 1) 1) = []"),        # K2
    ("(kLoop (.imm [5]) 1) = [0]", "(kLoop (.imm [5]) 1) = []"),                                             # K3
    ("(BitVec.ofInt 64 (-1))) = [0]", "(BitVec.ofInt 64 (-1))) = []"),                                       # K4
    ("(kStart 1 0 0) (kLoop (.slice 0 1) 1) kRet0) = true", "(kStart 1 0 0) (kLoop (.slice 0 1) 1) kRet0) = false"),  # K5
    ("kERet true] (kBody3 (kStart 2 0 0) (kLoop (.slice 0 1) 1) kRet0) = true",
     "kERet true] (kBody3 (kStart 2 0 0) (kLoop (.slice 0 1) 1) kRet0) = false"),                            # K6
    ("kERet true] (kBody3 (kStart 2 1 0) (kLoop (.slice 0 1) 1) kRet0) = [0]",
     "kERet true] (kBody3 (kStart 2 1 0) (kLoop (.slice 0 1) 1) kRet0) = []"),                               # K7
    ("kERet false] (kBody3 (kStart 2 1 0) (kLoop (.slice 0 1) 1) kRet0) = true",
     "kERet false] (kBody3 (kStart 2 1 0) (kLoop (.slice 0 1) 1) kRet0) = false"),                           # K8
    ("okK 2 [kEnt 10000] (kLoop (.slice 0 1) 2) = true", "okK 2 [kEnt 10000] (kLoop (.slice 0 1) 2) = false"),  # P1
    ("refK 1 [kEnt 10000] (kLoop (.slice 0 1) 2) = [0]", "refK 1 [kEnt 10000] (kLoop (.slice 0 1) 2) = []"),  # P2
    ("refK 2 [kEnt 10000] (kLoop (.slice 0 1) 1) = [0]", "refK 2 [kEnt 10000] (kLoop (.slice 0 1) 1) = []"),  # P3
    ("= some (1, some 7) := by", "= some (1, some 8) := by"),                                                # P4
    ("= some (1, none) := by", "= some (1, some 7) := by"),                                                  # P4g
    ("(kMain (.slice 2 1)) 3 0 1 = none", "(kMain (.slice 2 1)) 3 0 1 ≠ none"),                              # P5
]
for old, new in R:
    n = s.count(old)
    if n != 1:
        sys.exit(f"REFUSED: {old!r} occurs {n} times")
    s = s.replace(old, new)
open(dst, "x" if dst.endswith(".new") else "w", encoding="utf-8").write(s)
print(f"{len(R)} replacements; predicted errors: {len(R)}, one per example")
