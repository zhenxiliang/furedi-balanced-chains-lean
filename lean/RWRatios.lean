import RWShift

/-!
# The cumulative axes expressed by the normalized signed walk

Before reservations the two target axes are obtained by clipping
the middle portion of the signed walk at zero. The row estimates use
the lower and upper turning points, respectively. All indices k on
the axes are strict prefixes, hence the shift to k-1 in the walk.
-/
namespace Furedi.Outer.Design
open Finset Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {n m q h X a b k i j : ℕ} {long : Bool}

def psiRatio (n q h X : ℕ) (long : Bool) (i : ℕ) : ℝ :=
  (psi n q h X long i : ℝ) / W n

namespace Base
variable (D : Base n m q h X long) (C : Turns D.book a b)
include C

lemma low_total_ratio (k : ℕ) :
    (D.book.lowTotal a k : ℝ)/W n = -psiRatio n q h X long (min (k-1) a) := by
  have e := congrArg (Int.cast (R:=ℝ)) (D.low_count C k)
  rw [Int.cast_natCast,Int.cast_neg] at e
  rw [Book.lowTotal,e,neg_div,psiRatio]

lemma high_total_ratio (k : ℕ) :
    (D.book.highTotal b k : ℝ)/W n = psiRatio n q h X long b -
      psiRatio n q h X long (max (k-1) b) := by
  have e := congrArg (Int.cast (R:=ℝ)) (D.high_count C k)
  simp only [Int.cast_sub,Int.cast_natCast] at e
  rw [Book.highTotal,Nat.cast_sub (Design.before_mono D.book.rawRows (min_le_left k (b+1))),e,sub_div,psiRatio,psiRatio]

lemma target_total_ratio (k : ℕ) :
    (before D.book.rawCols k : ℝ)/W n =
      psiRatio n q h X long (min b (max a (k-1))) - psiRatio n q h X long a := by
  have e := congrArg (Int.cast (R:=ℝ)) (D.goal_count C k)
  rw [Int.cast_natCast,Int.cast_sub] at e
  rw [e,sub_div,psiRatio,psiRatio]

lemma low_population_ratio (ha : a ≤ q+1) :
    (D.book.lowTotal a (q+2) : ℝ)/W n = -psiRatio n q h X long a := by
  rw [D.low_total_ratio C,min_eq_right (by omega)]

lemma low_target_ratio (ha : a ≤ q+1) (k : ℕ) :
    (D.book.lowTargets a k : ℝ)/W n =
      min (psiRatio n q h X long (min b (max a (k-1)))) 0 - psiRatio n q h X long a := by
  rw [Book.lowTargets,Nat.cast_min,← min_div_div_right (Nat.cast_nonneg _),
    D.target_total_ratio C,D.low_population_ratio C ha,← min_sub_sub_right,zero_sub]

lemma high_target_ratio (ha : a ≤ q+1) (k : ℕ) :
    (D.book.highTargets a k : ℝ)/W n =
      max (psiRatio n q h X long (min b (max a (k-1)))) 0 := by
  have hp := D.target_total_ratio C k
  have hq := D.low_population_ratio C ha
  rw [Book.highTargets]
  rcases le_total (D.book.lowTotal a (q+2)) (before D.book.rawCols k) with he|he
  · have eq := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he)
      (Nat.cast_nonneg (W n))
    rw [Nat.cast_sub he,sub_div,max_eq_left (by linarith only [hp,hq,eq])]
    linarith only [hp,hq]
  have eq := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he)
    (Nat.cast_nonneg (W n))
  rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero,zero_div,max_eq_right (by linarith only [hp,hq,eq])]

end Base

namespace Sorted
variable {D : Base n m q h X long} (H : Sorted (Reserve.high h) D.book a b)
    (s : Sizing n m q h X) (hh : 10000 ≤ h)
include s hh

lemma low_ratio (k : ℕ) :
    -psiRatio n q h X long (min (k-1) a) - 1/25000000 <
      (before H.axes.lowRod k:ℝ)/W n ∧
    (before H.axes.lowRod k:ℝ)/W n ≤ -psiRatio n q h X long (min (k-1) a) := by
  rw [← D.low_total_ratio H.cuts]
  exact ⟨by linarith only [(abs_lt.mp (H.low_shift s hh k)).1],
    div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (H.low_deduction (Reserve.high_sized hh) k).1) (Nat.cast_nonneg _)⟩

lemma high_ratio (k : ℕ) :
    psiRatio n q h X long b - psiRatio n q h X long (max (k-1) b) - 1/25000000 <
      (before H.axes.highRod k:ℝ)/W n ∧
    (before H.axes.highRod k:ℝ)/W n ≤
      psiRatio n q h X long b - psiRatio n q h X long (max (k-1) b) := by
  rw [← D.high_total_ratio H.cuts]
  exact ⟨by linarith only [(abs_lt.mp (H.high_shift s hh k)).1],
    div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (H.high_deduction (Reserve.high_sized hh) k).1) (Nat.cast_nonneg _)⟩

lemma low_goal_ratio (ha : a ≤ q+1) (k : ℕ) :
    min (psiRatio n q h X long (min b (max a (k-1)))) 0 - psiRatio n q h X long a -
      1/25000000 < (before H.axes.lowGoal k:ℝ)/W n ∧
    (before H.axes.lowGoal k:ℝ)/W n ≤
      min (psiRatio n q h X long (min b (max a (k-1)))) 0 - psiRatio n q h X long a := by
  rw [← D.low_target_ratio H.cuts ha]
  exact ⟨by linarith only [(abs_lt.mp (H.low_goal_shift s hh k)).1],
    div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (H.low_goal_deduction (Reserve.high_sized hh) k).1) (Nat.cast_nonneg _)⟩

lemma high_goal_ratio (ha : a ≤ q+1) (k : ℕ) :
    max (psiRatio n q h X long (min b (max a (k-1)))) 0 - 1/25000000 <
      (before H.axes.highGoal k:ℝ)/W n ∧
    (before H.axes.highGoal k:ℝ)/W n <
      max (psiRatio n q h X long (min b (max a (k-1)))) 0 + 1/25000000 := by
  rw [← D.high_target_ratio H.cuts ha]
  have := abs_lt.mp (H.high_goal_shift s hh k)
  constructor <;> linarith only [this.1,this.2]

end Sorted
end
end Furedi.Outer.Design
