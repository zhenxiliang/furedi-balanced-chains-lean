import RWFourLoss
import RWEnds

/-! The four signed-walk estimates and the exact saturation tests at
the new threshold. Endpoints independent of the error budget reuse
the same empty/full lemmas as for the higher threshold. -/
namespace Furedi.Outer.Design
open Finset Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n m q h X a b k i j : ℕ} {long : Bool}

namespace Sizing
variable (s : Sizing n m q h X) (hh : 400 ≤ h)
include s hh

lemma displacement400 (he : i ≤ j + 4*h^2*copies n) :
    (i:ℝ)/W n < (j:ℝ)/W n + 1/100000 := by
  have h : (i:ℝ) ≤ (j:ℝ) + ((4*h^2*copies n : ℕ):ℝ) := by exact_mod_cast he
  have hb := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (W n))
  rw [add_div] at hb
  exact hb.trans_lt (add_lt_add_left (s.reservedCount400 hh le_rfl) _)

lemma downward400 (he : i ≤ j ∧ j ≤ i + 4*h^2*copies n) :
    (j:ℝ)/W n - 1/100000 < (i:ℝ)/W n ∧ (i:ℝ)/W n ≤ (j:ℝ)/W n :=
  ⟨sub_lt_iff_lt_add.mpr (s.displacement400 hh he.2),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr he.1) (Nat.cast_nonneg _)⟩

end Sizing

namespace Sorted
variable {D : Base n m q h X long} (H : Sorted (Reserve.high h) D.book a b)
    (s : Sizing n m q h X) (hh : 400 ≤ h)
include s hh

lemma low_ratio400 (k : ℕ) :
    -psiRatio n q h X long (min (k-1) a) - 1/100000 <
      (before H.axes.lowRod k:ℝ)/W n ∧
    (before H.axes.lowRod k:ℝ)/W n ≤ -psiRatio n q h X long (min (k-1) a) := by
  rw [← D.low_total_ratio H.cuts]
  exact s.downward400 hh (H.low_deduction (Reserve.high_sized400 hh) k)

lemma high_ratio400 (k : ℕ) :
    psiRatio n q h X long b - psiRatio n q h X long (max (k-1) b) - 1/100000 <
      (before H.axes.highRod k:ℝ)/W n ∧
    (before H.axes.highRod k:ℝ)/W n ≤
      psiRatio n q h X long b - psiRatio n q h X long (max (k-1) b) := by
  rw [← D.high_total_ratio H.cuts]
  exact s.downward400 hh (H.high_deduction (Reserve.high_sized400 hh) k)

lemma low_goal_ratio400 (ha : a ≤ q+1) (k : ℕ) :
    min (psiRatio n q h X long (min b (max a (k-1)))) 0 - psiRatio n q h X long a -
      1/100000 < (before H.axes.lowGoal k:ℝ)/W n ∧
    (before H.axes.lowGoal k:ℝ)/W n ≤
      min (psiRatio n q h X long (min b (max a (k-1)))) 0 - psiRatio n q h X long a := by
  rw [← D.low_target_ratio H.cuts ha]
  exact s.downward400 hh (H.low_goal_deduction (Reserve.high_sized400 hh) k)

lemma high_goal_ratio400 (ha : a ≤ q+1) (k : ℕ) :
    max (psiRatio n q h X long (min b (max a (k-1)))) 0 - 1/100000 <
      (before H.axes.highGoal k:ℝ)/W n ∧
    (before H.axes.highGoal k:ℝ)/W n <
      max (psiRatio n q h X long (min b (max a (k-1)))) 0 + 1/100000 := by
  rw [← D.high_target_ratio H.cuts ha]
  obtain ⟨ha,hb⟩ := H.high_goal_deduction (Reserve.high_sized400 hh) k
  exact ⟨sub_lt_iff_lt_add.mpr (s.displacement400 hh hb),s.displacement400 hh ha⟩

include H in
lemma columns_ratio400 (k : ℕ) :
    psiRatio n q h X long (min b (max a (k-1))) - psiRatio n q h X long a - 1/100000 <
      (before ((Reserve.high h).cols D.book) k:ℝ)/W n ∧
    (before ((Reserve.high h).cols D.book) k:ℝ)/W n ≤
      psiRatio n q h X long (min b (max a (k-1))) - psiRatio n q h X long a := by
  rw [← D.target_total_ratio H.cuts]
  have e := H.paid.col_prefix k
  have h₁ := (Reserve.high_sized400 hh).cols D.book k
  exact s.downward400 hh (by omega)

lemma high_goal_zero_of_ratio400 (ha : a ≤ q+1) (k : ℕ)
    (hp : psiRatio n q h X long (min b (max a (k-1))) ≤ -(1/100000)) :
    before H.axes.highGoal k = 0 := by
  have ht := (H.low_ratio400 s hh (q+2)).1
  rw [min_eq_right (by omega)] at ht
  have hu := (H.columns_ratio400 s hh k).2
  have hw : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have he : (before ((Reserve.high h).cols D.book) k:ℝ)/W n <
      (before H.axes.lowRod (q+2):ℝ)/W n := by linarith only [ht,hu,hp]
  rw [div_lt_div_iff_of_pos_right hw,Nat.cast_lt] at he
  rw [H.high_goal,Nat.sub_eq_zero_of_le he.le]

lemma low_goal_full_of_ratio400 (ha : a ≤ q+1) (k : ℕ)
    (hp : 1/100000 ≤ psiRatio n q h X long (min b (max a (k-1)))) :
    before H.axes.lowGoal k = before H.axes.lowRod (q+2) := by
  have ht := (H.low_ratio400 s hh (q+2)).2
  rw [min_eq_right (by omega)] at ht
  have hu := (H.columns_ratio400 s hh k).1
  have hw : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have he : (before H.axes.lowRod (q+2):ℝ)/W n <
      (before ((Reserve.high h).cols D.book) k:ℝ)/W n := by linarith only [ht,hu,hp]
  rw [div_lt_div_iff_of_pos_right hw,Nat.cast_lt] at he
  rw [H.low_goal,min_eq_right he.le]

end Sorted
end
end Furedi.Outer.Design
