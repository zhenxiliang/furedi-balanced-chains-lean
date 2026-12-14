import RWRatios

/-!
# Exact empty and full prefixes

Quantile inversion at the first or last cell requires exact zeros and
saturation. The signed column threshold has to absorb the reservation
displacement before either endpoint can be used.
-/
namespace Furedi.Outer.Design.Sorted
open Finset Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n m q h X a b k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

section Boundaries
variable (H : Sorted Y A a b)

lemma low_rod_zero : before H.axes.lowRod 0 = 0 := before_zero _

lemma low_rod_full (hk : a < k) :
    before H.axes.lowRod k = before H.axes.lowRod (q+2) := by
  rcases le_total k (q+2) with e|e
  · symm
    apply before_pad _ e
    intro i hi
    change (if i ≤ a then Y.rows A i else 0) = 0
    rw [if_neg (by omega)]
  exact before_pad _ e H.axes.lowRod_end

lemma high_rod_zero (hk : k ≤ b+1) : before H.axes.highRod k = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  change (if b < i then Y.rows A i else 0) = 0
  rw [if_neg (by omega)]

lemma high_rod_full (hk : q+2 ≤ k) :
    before H.axes.highRod k = before H.axes.highRod (q+2) :=
  before_pad _ hk H.axes.highRod_end

lemma low_goal_zero (hk : k ≤ a+1) : before H.axes.lowGoal k = 0 := by
  have e := H.paid.col_prefix k
  rw [H.cuts.low_empty hk] at e
  change before (Y.lowCols A a) k = 0
  rw [Y.low_cols_prefix]
  omega

lemma low_goal_full (hk : h+2 ≤ k) :
    before H.axes.lowGoal k = before H.axes.lowRod (q+2) := by
  rw [H.axes.low_total]
  exact before_pad _ hk H.axes.lowGoal_end

lemma high_goal_full (hk : b < k) :
    before H.axes.highGoal k = before H.axes.highRod (q+2) := by
  rw [H.axes.high_total]
  rcases le_total k (h+2) with e|e
  · symm
    apply before_pad _ e
    intro i hi
    have he : A.rawCols i = 0 := Nat.sub_eq_zero_of_le (H.cuts.high i (by omega))
    change Y.highCols A a i = 0
    rw [Reserve.highCols,Reserve.cols,he,Nat.zero_sub,Nat.zero_sub]
  exact before_pad _ e H.axes.highGoal_end

end Boundaries

section Clipping
variable {D : Base n m q h X long}
    (H : Sorted (Reserve.high h) D.book a b)
    (s : Sizing n m q h X) (hh : 10000 ≤ h)
include s hh

include H in
lemma columns_ratio (k : ℕ) :
    psiRatio n q h X long (min b (max a (k-1))) - psiRatio n q h X long a - 1/25000000 <
      (before ((Reserve.high h).cols D.book) k:ℝ)/W n ∧
    (before ((Reserve.high h).cols D.book) k:ℝ)/W n ≤
      psiRatio n q h X long (min b (max a (k-1))) - psiRatio n q h X long a := by
  have e := congrArg (fun x : ℕ => (x:ℝ)/W n) (H.paid.col_prefix k)
  dsimp only at e
  rw [Nat.cast_add,add_div,D.target_total_ratio H.cuts] at e
  have hp := s.reservedCol hh D.book k
  have hn : 0 ≤ (before ((Reserve.high h).reservedCols D.book) k:ℝ)/W n := by positivity
  constructor <;> linarith only [e,hp,hn]

lemma high_goal_zero_of_ratio (ha : a ≤ q+1) (k : ℕ)
    (hp : psiRatio n q h X long (min b (max a (k-1))) ≤ -(1/25000000)) :
    before H.axes.highGoal k = 0 := by
  have ht := (H.low_ratio s hh (q+2)).1
  rw [min_eq_right (by omega)] at ht
  have hu := (H.columns_ratio s hh k).2
  have hw : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have he : (before ((Reserve.high h).cols D.book) k:ℝ)/W n <
      (before H.axes.lowRod (q+2):ℝ)/W n := by linarith only [ht,hu,hp]
  rw [div_lt_div_iff_of_pos_right hw,Nat.cast_lt] at he
  rw [H.high_goal,Nat.sub_eq_zero_of_le he.le]

lemma low_goal_full_of_ratio (ha : a ≤ q+1) (k : ℕ)
    (hp : 1/25000000 ≤ psiRatio n q h X long (min b (max a (k-1)))) :
    before H.axes.lowGoal k = before H.axes.lowRod (q+2) := by
  have ht := (H.low_ratio s hh (q+2)).2
  rw [min_eq_right (by omega)] at ht
  have hu := (H.columns_ratio s hh k).1
  have hw : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have he : (before H.axes.lowRod (q+2):ℝ)/W n <
      (before ((Reserve.high h).cols D.book) k:ℝ)/W n := by linarith only [ht,hu,hp]
  rw [div_lt_div_iff_of_pos_right hw,Nat.cast_lt] at he
  rw [H.low_goal,min_eq_right he.le]

end Clipping
end
end Furedi.Outer.Design.Sorted
