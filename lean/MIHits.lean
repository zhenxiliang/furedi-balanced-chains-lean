import MIEngine
import RWHints

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Middle
open Rewire
variable {L U a b j t : ℕ} {I J : Band}

def hinted (h : ℕ) (phase : Bool) (L U boxes x y z : ℕ) : Bool :=
  (record h phase L U).hinted h (2*L-1) (2*U-1) boxes x y z

theorem hint_leaf (h : ℕ) (phase : Bool) (L U boxes x y z : ℕ)
    (t : admissible h phase L U) (ok : hinted h phase L U boxes x y z) :
    Meets h phase L U := by
  intro n m q X s D hh a b
  obtain ⟨F,A,C⟩ := evaluate_sound s D hh (inputs s D a b) t
  have l : 1≤L := of_decide_eq_true ((Bool.and_eq_true _ _).mp t).1
  exact C.hinted_central (domain s (by omega) l a b) s ok

end Middle

end
end Furedi.Outer.Design
