#!/usr/bin/env python3
"""mk_routertiedwit.py — the closed witness of K7.router_triple_x86_tied (E-C4 (2), k7/EC4-TIED-PREDICTIONS.md T4).

Both outputs copy k7/probes/RouterWit.lean's lines 17-378 (row 680's zero world σZ, its W87 proof, the checked rig RZ at
ilenR/baseR/CF/PL/layR σZ, the machine cpuR σZ 0 baseR, the concrete run hs1 to σ1, and hcode1) at blob cd3e44a4798f, byte for
byte except `namespace RW` -> the new namespace, and keep its five imports, plus K7.RouterTied.
  --probe  writes k7/probes/RouterTiedWitProbe.lean: the copy and ONE #eval that runs the zero world's machine and prints every
           step count at which rip = ret0, with its stopped flag, its CB word and CODE cell. A scratch measurement, logged.
  --main LOG  reads that #eval's printed list from LOG, takes the one step N at which the machine is at ret0 and not stopped
           (refusing unless there is exactly one), and writes k7/probes/RouterTiedWit.lean: the copy, wT := the theorem applied
           with every premise discharged (wW3's argument text, name changed), the machine facts at N by `decide +kernel`, and the
           MAIN-side theorem.
Outputs are opened 'x'. --check prints instead of writing.
"""
import re
import subprocess
import sys

SRC = "k7/probes/RouterWit.lean"
SRC_BLOB = "cd3e44a4798f03dc0b9687ac86ba2bf10bf93b1a"
FIRST, LAST = 17, 378   # 1-based, inclusive: `namespace K7` .. `theorem hcode1 …`


def die(msg):
    sys.exit(f"mk_routertiedwit: REFUSED: {msg}")


def git(*a):
    return subprocess.run(["git", *a], check=True, capture_output=True).stdout.decode()


def copy_block(root, ns):
    blob = git("-C", root, "rev-parse", f"HEAD:{SRC}").strip()
    if blob != SRC_BLOB:
        die(f"{SRC} at HEAD is blob {blob}, expected {SRC_BLOB}")
    ls = git("-C", root, "show", f"HEAD:{SRC}").splitlines(keepends=True)
    imports = [l for l in ls[:FIRST - 1] if l.startswith("import ")]
    if len(imports) != 5:
        die(f"{len(imports)} import lines before line {FIRST}, expected 5")
    blk = ls[FIRST - 1:LAST]
    if blk[0] != "namespace K7\n" or not blk[-1].startswith("theorem hcode1 "):
        die("the copied range does not start at `namespace K7` and end at hcode1")
    n = sum(1 for l in blk if l == "namespace RW\n")
    if n != 1:
        die(f"`namespace RW` occurs {n} times in the range")
    out = [f"namespace {ns}\n" if l == "namespace RW\n" else l for l in blk]
    if sum(1 for a, b in zip(blk, out) if a != b) != 1:
        die("the copy changed other than one line")
    wW3 = [i for i, l in enumerate(ls) if l.startswith("def wW3 := router_triple_x86 ")]
    if len(wW3) != 1:
        die("wW3's definition not found once")
    i = wW3[0]
    app = [ls[i]]
    while ls[i + 1].startswith("  "):
        i += 1
        app.append(ls[i])
    return imports, "".join(out), "".join(app)


HEADER = """/- E-C4 (2) at K7 (k7/EC4-TIED-PREDICTIONS.md T4): {what}
   k7/probes/RouterWit.lean's lines 17-378 (row 680's zero world σZ: 87 cells, every cell 0; its W87 proof; the checked rig RZ;
   the machine `cpuR σZ 0 baseR`; the concrete run hs1 to σ1) are copied by k7/tools/mk_routertiedwit.py at blob cd3e44a4798f,
   the namespace renamed. A probe: outside every default build target, checked per file. -/
"""


def probe_text(imports, blk):
    return (HEADER.format(what="the scratch MEASUREMENT for the witness: every step at which the zero world's machine is at ret0.")
            + "".join(imports) + "import K7.RouterTied\n\n" + blk + "\n"
            "/-- Every step count n < 1000 at which the machine is at the driver's return point, with its stopped flag, the CB word\n"
            "    and the CODE cell (cell 1). One fold over `X86.stepP` (runP p (n + 1) s = runP p n (stepP p s)), so each step is\n"
            "    computed once. One printed list, read by mk_routertiedwit.py --main. -/\n"
            "#eval ((List.range 1000).foldl (fun (acc : X86.Cpu × List (Nat × Bool × Nat × Nat)) n =>\n"
            "    let s := acc.1\n"
            "    (X86.stepP PL s, if s.rip == (layR σZ).ret0 then acc.2 ++ [(n, s.stopped, (S3.rd s.mem (layR σZ).cb).toNat,\n"
            "      (S3.rd s.mem (cellAddr (scaleLay 0) (BitVec.ofNat 64 1))).toNat)] else acc.2))\n"
            "  (cpuR σZ 0 baseR, [])).2.take 4\n\n"
            "end RWTP\nend K7\n")


def main_text(imports, blk, app, N):
    wT = app.replace("def wW3 := router_triple_x86 ", "def wT := router_triple_x86_tied ", 1)
    if wT == app:
        die("wW3's application text did not change")
    M = N + 1
    return (HEADER.format(what="the closed WITNESS of `router_triple_x86_tied`, and its MAIN side.")
            + "".join(imports) + "import K7.RouterTied\n\n" + blk + f"""
/-! ## The tied router triple at σZ, every premise discharged (wW3's argument text, the theorem's name changed) -/
{wT}
/-! ## The machine, RUN by the kernel: one return, at step {N}, with DONE (N measured by k7/probes/RouterTiedWitProbe.lean) -/
abbrev sZ : X86.Cpu := cpuR σZ 0 baseR

theorem mach_done : (X86.runP PL {N} sZ).stopped = false ∧ (X86.runP PL {N} sZ).rip = (layR σZ).ret0 ∧
    S3.rd (X86.runP PL {N} sZ).mem (layR σZ).cb = S3.stDone := by decide +kernel
theorem mach_only : ∀ n, n < {M} → (X86.runP PL n sZ).stopped = false → (X86.runP PL n sZ).rip = (layR σZ).ret0 → n = {N} := by
  decide +kernel
theorem mach_stop : (X86.runP PL {M} sZ).stopped = true := by decide +kernel

/-- At no step is the machine at the return point with a STATUS other than DONE. -/
theorem mach_ret_done {{mm : Nat}} {{code : W}} (h : S3.Returned (layR σZ) code (X86.runP PL mm sZ)) : code = S3.stDone := by
  obtain ⟨hs, hr, -, hc⟩ := h
  by_cases hlt : mm < {M}
  · have e := mach_only mm hlt hs hr
    subst e
    rw [← hc]; exact mach_done.2.2
  · exfalso
    have e : mm = {M} + (mm - {M}) := by omega
    rw [e, X86.runP_add, X86.runP_stopped _ _ _ mach_stop, mach_stop] at hs
    cases hs

/-- **The MAIN side.** At σZ: R4's post-state on the final store σ1, AND a DONE word state REACHED by the word run, R3-related
    at the machine, its words related to the result, its memory related to σ1 through the layout. The OVF branch is refuted by
    RUNNING the machine (`mach_ret_done`); RES by `resWhy_false` at the rig's ENV and STACK premises. -/
theorem wT_main : RegionAt 0 87 (postF (fun a => (σZ.H.lookup a).getD 0) 0) σ1 ∧ ∃ mm k ws m',
    WN TF k (.run MF (capWords scaleLay 0 87) [], scaleMem σZ) (.done ws, m') ∧ k + 3 ≤ mm ∧
    S3.R3 CF PL (layR σZ) (.done ws, m') (X86.runP PL mm sZ) ∧
    VRel TF scaleLay σ1 tcap (valOf (.const (.cap 0))) ws ∧ Layout σ1 scaleLay ∧ MemRel scaleLay σ1 m' := by
  obtain ⟨hpost, mm, ⟨k, ws, m', hW, hk, hR, hv, hl, hm⟩ | ⟨k, W', hW, hov, -, hR⟩ | ⟨j, Wr, hj, hwhy, -⟩⟩ := wT
  · exact ⟨hpost, mm, k, ws, m', hW, hk, hR, hv, hl, hm⟩
  · exfalso
    obtain ⟨st, wm⟩ := W'
    simp only at hov
    subst hov
    exact absurd (mach_ret_done hR.1) (by decide)
  · exfalso
    rw [F_tbl_nil] at hj
    exact S3.resWhy_false hj hEnvF hStkF hwhy

end RWT
end K7
#print axioms K7.RWT.wT
#print axioms K7.RWT.mach_ret_done
#print axioms K7.RWT.wT_main
""")


def main():
    args = sys.argv[1:]
    check = "--check" in args
    root = git("rev-parse", "--show-toplevel").strip()
    if "--probe" in args:
        imports, blk, _ = copy_block(root, "RWTP")
        out, text = "k7/probes/RouterTiedWitProbe.lean", probe_text(imports, blk)
    elif "--main" in args:
        log = args[args.index("--main") + 1]
        raw = open(log, encoding="utf-8").read()
        lists = re.findall(r"^\[\((?:.|\n)*?\)\]$", raw, re.M)
        if len(lists) != 1:
            die(f"{len(lists)} printed lists in {log}, expected 1")
        tup = re.findall(r"\((\d+), (true|false), (\d+), (\d+)\)", lists[0])
        live = [t for t in tup if t[1] == "false"]
        if len(live) != 1:
            die(f"{len(live)} unstopped return points in the measurement, expected exactly 1: {tup}")
        N = int(live[0][0])
        if not any(int(t[0]) == N + 1 and t[1] == "true" for t in tup):
            die(f"the measurement does not show the machine STOPPED at step N + 1 = {N + 1} (mach_stop would be a false decide)")
        print(f"mk_routertiedwit: measured {len(tup)} return-point entries; the one unstopped at N = {N} (CB {live[0][2]}, "
              f"CODE cell {live[0][3]})", file=sys.stderr)
        imports, blk, app = copy_block(root, "RWT")
        out, text = "k7/probes/RouterTiedWit.lean", main_text(imports, blk, app, N)
    else:
        die("give --probe or --main LOG")
    if check:
        sys.stdout.write(text)
        return
    with open(f"{root}/{out}", "x", encoding="utf-8") as f:
        f.write(text)
    print(f"mk_routertiedwit: WROTE {out} ({text.count(chr(10))} lines)", file=sys.stderr)


if __name__ == "__main__":
    main()
