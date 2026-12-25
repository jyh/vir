/-
  STATUS-vir row 588 stage 2 (PREDICTIONS-ADLER-STATICS AS4): three of S2B `compile_refines_noovf`'s four semantic premises for
  adler32_z's typed instance, as row 586's EnvUv (tools/mk_s2_av.py). `EnvRel` is ONE `VRel.cap`, by the generic `envRel_cap1` below;
  `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsAv

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- EnvRel for ONE cap parameter, at ANY table and layout (generic: names no program). EnvCv's `envRel_cap2` with its second
    `VRel.cap` dropped. -/
theorem envRel_cap1 {T : Table} {lay : Int → W} {σ : Store} {p : Int} {n : Nat} (hp : σ.R.lookup p = some n) :
    VIRC.B.EnvRel T lay σ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) [lay p, BitVec.ofNat 64 n] := by
  have h := VIRC.B.EnvRel.cons (T := T) (lay := lay) (VIRC.B.VRel.cap (T := T) (lay := lay) hp) .nil
  simpa [valOf, tcap] using h

/-- **av_compile_noovf.** adler32_z's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every
    returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at `bits 64`.
    The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap1` (buf's cap b); `Layout`/`MemRel` are `loader_ok`'s.
    Open: `hsrc`. -/
theorem av_compile_noovf (adler len b : Int) (Lb : Nat) (σ : Store) (ha : inRange adler = true) (hl : inRange len = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hb : σ.R.lookup b = some Lb)
    (hsrc : SrcInRange (instL 0 [.const (.cap b)] (eTyA adler len), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap b)] (eTyA adler len), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γa (eTyA adler len) []).2 n
          (.run (lower2T Γa (eTyA adler len) []).1 [scaleLay b, BitVec.ofNat 64 Lb] [], scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γa (eTyA adler len) []).2 scaleLay σ' avTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γa [true] (eTyA adler len) avTr [.const (.cap b)] _
    (av_typedB adler len) (av_wfB adler len) (av_fnOk adler len) (av_ok2 adler len ha hl) (av_hlen b) (av_good b)
    (av_hT adler len) (envRel_cap1 hb) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.envRel_cap1
#print axioms Brownfield.S2BE.av_compile_noovf
