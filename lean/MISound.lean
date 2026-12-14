import MIRange
import IMNarrowSound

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

theorem Certified.sound (t : Certified h long L U) : Meets h long L U := by
  induction t with
  | vacant L U a => exact empty_leaf h long L U a
  | active L U k x y z a c => exact brief_leaf h long L U k x y z a c
  | link _ _ ha hb => exact join ha hb

theorem confirm_whole (t : Confirm h) : Whole h :=
  fun c => (t c).sound

theorem solved (s : Sizing n m q h X) (D : Base n m q h X long)
    (u : h<400) (w : Confirm h) (e : ↥(lev n m) ≃ ↥(lev n (m+1)))
    (cp : ∀ z,z.val ⊆ (e z).val) : Nonempty (Inner.CentralPartition e) :=
  all_of_whole s D u (confirm_whole w) e cp

end Middle

end
end Furedi.Outer.Design
