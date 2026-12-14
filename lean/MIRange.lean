import MIEngine
import RWHints
import IMNarrow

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

def precise (h : ℕ) (phase : Bool) (L U boxes x y z : ℕ) : Bool :=
  let p := remainder h L U phase
  let r := curve L U
  let d := grad L U
  narrowTest h phase L U r d p &&
    (narrowTable h phase L U r d p).hinted h (2*L-1) (2*U-1) boxes x y z

/-- A partition of an integer interval into disjoint decidable leaves.
All numerical data are arguments of tests checked inside Lean. -/
inductive Certified (h : ℕ) (phase : Bool) : ℕ → ℕ → Prop where
  | vacant (L U : ℕ) (v : vacuous h phase L U) : Certified h phase L U
  | active (L U boxes x y z : ℕ) (t : admissible h phase L U)
      (p : precise h phase L U boxes x y z) : Certified h phase L U
  | link {L R U : ℕ} (a : Certified h phase L R) (b : Certified h phase (R+1) U) :
      Certified h phase L U

def Confirm (h : ℕ) := ∀ c, Certified h c (max 2102 (leftM h)) (rightM h)

lemma duplex (l : Certified h false (max 2102 (leftM h)) (rightM h))
    (r : Certified h true (max 2102 (leftM h)) (rightM h)) : Confirm h := by
  intro c
  cases c
  · exact l
  exact r

end Middle

end
end Furedi.Outer.Design
