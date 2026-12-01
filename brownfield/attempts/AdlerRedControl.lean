/-
  STATUS-vir row 530, AD6's discriminating control (evidence READ-532 F2: a red must say where it stopped). `adw` (RefuteAdler)
  shows that the S1 run of T(adler32_z) at adler = 1, buf = 0, len = 16 STICKS from a 15-cell region. Here the same run from a
  16-cell region (the same alloc, one cell more) reaches `done`. The two stores differ only in cell 15, so the stick is at the
  first access to offset 15: in the tail-16 path the loads run in increasing order, so that is the 16th load.
-/
import Brownfield.RefuteAdler

namespace Brownfield
open VIRC VIRL1 VIRL2

def wstore16 : Store :=
  ⟨Store.fill (Store.empty ⊎ Store.empty).H 0 0 16, (Store.empty ⊎ Store.empty).R.insert 0 16⟩

def isDone (s : St × Store) : Bool :=
  match s.1 with
  | .done _ => true
  | _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem adw16 : isDone (runIR 1000 (.run (tl_adler 1 0 16) [] [], wstore16)) = true := by
  decide

end Brownfield
