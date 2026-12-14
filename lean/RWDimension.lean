import RWConclude
import DWStart

/-! The dimensional assumptions of the assembly follow from Sizing. -/
namespace Furedi.Outer.Design
open Finset BooleanExtensions Rewire
open scoped Classical
noncomputable section

variable {n m q h X : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}

namespace Sizing
variable (s : Sizing n m q h X)
include s

lemma middle_setup : (Reserve.middle h).Good q :=
  Reserve.middle_good s.height (Reserve.q_lower s.params s.height)

lemma high_setup (hh : 10000 ≤ h) : (Reserve.high h).Good q :=
  Reserve.high_good hh (Reserve.q_lower s.params s.height)

theorem from_matrix (good : Y.Good q) (check : F.Check) : BalancedMin n :=
  check.minimum s.params s.space good (by have := s.start; omega) s.safe

theorem from_matrix_central (good : Y.Good q) (check : F.Check)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  check.central s.params s.space good (by have := s.start; omega) s.safe π hπ

theorem from_axes (good : Y.Good q) (Z : Axes F) (support : F.Support)
    (cuts : F.Separate) : BalancedMin n :=
  s.from_matrix good ((cuts.envelope Z.ordered).check support)

theorem from_axes_central (good : Y.Good q) (Z : Axes F) (support : F.Support)
    (cuts : F.Separate) (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  s.from_matrix_central good ((cuts.envelope Z.ordered).check support) π hπ

end Sizing
end
end Furedi.Outer.Design
