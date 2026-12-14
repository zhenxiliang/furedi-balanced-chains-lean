import RWLoss
import HGPositions

/-!
# Stability of the four population axes under reserving classes

Each of the two row prefixes can only decrease. Both the total
positive-column prefix and the low population can only decrease as
well. Thus taking a minimum or a truncated difference changes either
goal prefix by at most the same common bound, not twice that bound.
-/
namespace Furedi.Outer.Design
open Finset Rewire
open scoped Classical
noncomputable section

variable {n m q h X a b k i j : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

namespace Book

def lowTotal (A : Book n m q h long M U) (a k : ℕ) :=
  before A.rawRows (min k (a+1))

def highTotal (A : Book n m q h long M U) (b k : ℕ) :=
  before A.rawRows k - before A.rawRows (min k (b+1))

def lowTargets (A : Book n m q h long M U) (a k : ℕ) :=
  min (before A.rawCols k) (A.lowTotal a (q+2))

def highTargets (A : Book n m q h long M U) (a k : ℕ) :=
  before A.rawCols k - A.lowTotal a (q+2)

end Book

/-- An integer displacement bound, with no division or casting. -/
def Close (c x y : ℕ) : Prop := x ≤ y+c ∧ y ≤ x+c

namespace Sorted
variable (H : Sorted Y A a b) (G : Y.Sized)
include G

lemma low_deduction (k : ℕ) :
    before H.axes.lowRod k ≤ A.lowTotal a k ∧
    A.lowTotal a k ≤ before H.axes.lowRod k + 4*h^2*copies n := by
  change before (fun i => if i ≤ a then Y.rows A i else 0) k ≤ _ ∧
    _ ≤ before (fun i => if i ≤ a then Y.rows A i else 0) k + _
  rw [before_low,Book.lowTotal]
  have h₁ := H.paid.row_prefix (min k (a+1))
  have h₂ := G.rows A (min k (a+1))
  omega

lemma high_deduction (k : ℕ) :
    before H.axes.highRod k ≤ A.highTotal b k ∧
    A.highTotal b k ≤ before H.axes.highRod k + 4*h^2*copies n := by
  change before (fun i => if b < i then Y.rows A i else 0) k ≤ _ ∧
    _ ≤ before (fun i => if b < i then Y.rows A i else 0) k + _
  rw [before_high,Book.highTotal]
  have h₁ := H.paid.row_prefix (min k (b+1))
  have h₂ := H.paid.row_prefix k
  have h₃ := G.rows A k
  have h₄ := before_mono (Y.reservedRows A) (show min k (b+1) ≤ k from min_le_left _ _)
  omega

lemma low_goal_deduction (k : ℕ) :
    before H.axes.lowGoal k ≤ A.lowTargets a k ∧
    A.lowTargets a k ≤ before H.axes.lowGoal k + 4*h^2*copies n := by
  have h₁ := H.low_deduction G (q+2)
  have h₂ := H.paid.col_prefix k
  have h₃ := G.cols A k
  change before (Y.lowCols A a) k ≤ _ ∧ _ ≤ before (Y.lowCols A a) k + _
  rw [Y.low_cols_prefix,Book.lowTargets]
  change before (Y.lowRows A a) (q+2) ≤ _ ∧
    _ ≤ before (Y.lowRows A a) (q+2) + _ at h₁
  unfold Reserve.lowCount
  omega

lemma high_goal_deduction (k : ℕ) :
    Close (4*h^2*copies n) (before H.axes.highGoal k) (A.highTargets a k) := by
  have h₁ := H.low_deduction G (q+2)
  have h₂ := H.paid.col_prefix k
  have h₃ := G.cols A k
  change before (Y.lowRows A a) (q+2) ≤ _ ∧
    _ ≤ before (Y.lowRows A a) (q+2) + _ at h₁
  change Close _ (before (Y.highCols A a) k) _
  rw [Y.high_cols_prefix,Book.highTargets]
  unfold Reserve.lowCount Close
  omega

end Sorted

namespace Sizing
variable (s : Sizing n m q h X) (hh : 10000 ≤ h)
include s hh

lemma scaled_close (H : Close (4*h^2*copies n) i j) :
    |(i:ℝ)/W n - (j:ℝ)/W n| < 1/25000000 := by
  have hc := s.reservedCount hh (a := 4*h^2*copies n) le_rfl
  have bd {i j : ℕ} (he : i ≤ j + 4*h^2*copies n) :
      (i:ℝ)/W n < (j:ℝ)/W n + 1/25000000 := by
    have he' : (i:ℝ) ≤ (j:ℝ) + ((4*h^2*copies n : ℕ):ℝ) := by exact_mod_cast he
    have h₃ := div_le_div_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) (W n))
    rw [add_div] at h₃
    exact h₃.trans_lt (add_lt_add_left hc _)
  exact abs_lt.mpr ⟨by linarith only [bd H.2],by linarith only [bd H.1]⟩

end Sizing

namespace Sorted
variable (H : Sorted (Reserve.high h) A a b) (s : Sizing n m q h X) (hh : 10000 ≤ h)
include s hh

lemma low_shift (k : ℕ) :
    |(before H.axes.lowRod k:ℝ)/W n - (A.lowTotal a k:ℝ)/W n| < 1/25000000 := by
  have := H.low_deduction (Reserve.high_sized hh) k
  exact s.scaled_close hh (by unfold Close; omega)

lemma high_shift (k : ℕ) :
    |(before H.axes.highRod k:ℝ)/W n - (A.highTotal b k:ℝ)/W n| < 1/25000000 := by
  have := H.high_deduction (Reserve.high_sized hh) k
  exact s.scaled_close hh (by unfold Close; omega)

lemma low_goal_shift (k : ℕ) :
    |(before H.axes.lowGoal k:ℝ)/W n - (A.lowTargets a k:ℝ)/W n| < 1/25000000 := by
  have := H.low_goal_deduction (Reserve.high_sized hh) k
  exact s.scaled_close hh (by unfold Close; omega)

lemma high_goal_shift (k : ℕ) :
    |(before H.axes.highGoal k:ℝ)/W n - (A.highTargets a k:ℝ)/W n| < 1/25000000 :=
  s.scaled_close hh (H.high_goal_deduction (Reserve.high_sized hh) k)

end Sorted
end
end Furedi.Outer.Design
