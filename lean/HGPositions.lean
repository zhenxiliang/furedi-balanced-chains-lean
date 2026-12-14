import HGSorted

/-!
# Recovering all four ordinary cumulative axes from the signed walk

The signed difference Ψ is read at the appropriate turning point when
a prefix extends outside its active range. All reserved adjustments
are counts of whole classes with strictly smaller index.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {a b l : ℕ} {A : Book n m q h long M U} {Y : Reserve h}

lemma before_flat (f : ℕ → ℕ) (hk : i ≤ k) (hf : ∀ j, i ≤ j → j < k → f j = 0) :
    before f k = before f i := by
  symm
  apply sum_subset (range_mono hk)
  intro j hj hn
  rw [mem_range] at hj hn
  exact hf j (by omega) hj

namespace Turns
variable (C : Turns A a b)
include C

lemma low_empty (hk : k ≤ a+1) : before A.rawCols k = 0 := by
  rw [before]
  apply sum_eq_zero
  intro i hi
  rw [mem_range] at hi
  exact Nat.sub_eq_zero_of_le (C.low i (by omega))

lemma stable_rows (ha : a+1 ≤ k) (hb : k ≤ b+1) :
    before A.rawRows k = before A.rawRows (a+1) := by
  apply before_flat _ ha
  intro j hj h
  exact Nat.sub_eq_zero_of_le (C.middle _ (by omega) (by omega))

lemma stable_cols (hk : b+1 ≤ k) :
    before A.rawCols k = before A.rawCols (b+1) := by
  apply before_flat _ hk
  intro j hj _
  exact Nat.sub_eq_zero_of_le (C.high j (by omega))

end Turns

namespace Base
variable (D : Base n m q h X long)

lemma psi_prefix (k : ℕ) :
    psi n q h X long (k-1) = (before D.book.rawCols k:ℤ) - before D.book.rawRows k := by
  by_cases e : k=0
  · subst k
    simp [D.psi_zero]
  have a := D.book.raw_rows_sum k
  have b := D.book.raw_cols_sum k
  have z : D.book.targets = mainSize n q h X long := funext D.targets
  rw [z] at b
  rw [psi,Nat.sub_add_cancel (by omega)]
  omega

lemma low_count (C : Turns D.book a b) (k : ℕ) :
    (before D.book.rawRows (min k (a+1)):ℤ) = -psi n q h X long (min (k-1) a) := by
  have e := D.psi_prefix (min k (a+1))
  rw [C.low_empty (min_le_right _ _),show min k (a+1)-1 = min (k-1) a by omega] at e
  omega

lemma high_count (C : Turns D.book a b) (k : ℕ) :
    (before D.book.rawRows k:ℤ) - before D.book.rawRows (min k (b+1)) =
      psi n q h X long b - psi n q h X long (max (k-1) b) := by
  rcases le_total k (b+1) with e|e
  · rw [min_eq_left e,max_eq_right (by omega),sub_self,sub_self]
  have u := D.psi_prefix (b+1)
  have v := D.psi_prefix k
  rw [C.stable_cols e] at v
  rw [Nat.add_sub_cancel] at u
  rw [min_eq_right e,max_eq_left (by omega)]
  omega

lemma goal_count (C : Turns D.book a b) (k : ℕ) :
    (before D.book.rawCols k:ℤ) =
      psi n q h X long (min b (max a (k-1))) - psi n q h X long a := by
  have o := C.ordered
  by_cases e : k ≤ a+1
  · rw [C.low_empty e,max_eq_left (by omega),min_eq_right o,sub_self,Nat.cast_zero]
  have u := D.psi_prefix (a+1)
  rw [C.low_empty le_rfl,Nat.add_sub_cancel] at u
  rw [max_eq_right (by omega)]
  by_cases v : k ≤ b+1
  · have g := D.psi_prefix k
    rw [C.stable_rows (by omega) v] at g
    rw [min_eq_right (by omega)]
    omega
  have g := D.psi_prefix (b+1)
  rw [Nat.add_sub_cancel,C.stable_rows (by omega) le_rfl] at g
  rw [C.stable_cols (by omega),min_eq_left (by omega)]
  omega

end Base

namespace Sorted
variable {D : Base n m q h X long} (H : Sorted Y D.book a b)

lemma low_prefix (k : ℕ) :
    (before H.axes.lowRod k:ℤ) + before (Y.reservedRows D.book) (min k (a+1)) =
      -psi n q h X long (min (k-1) a) := by
  change (before (fun i => if i ≤ a then Y.rows D.book i else 0) k:ℤ) + _ = _
  rw [before_low,← Nat.cast_add,H.paid.row_prefix,D.low_count H.cuts]

lemma high_prefix (k : ℕ) :
    (before H.axes.highRod k:ℤ) + before (Y.reservedRows D.book) k =
      (before (Y.reservedRows D.book) (min k (b+1)):ℤ) +
      psi n q h X long b - psi n q h X long (max (k-1) b) := by
  change (before (fun i => if b < i then Y.rows D.book i else 0) k:ℤ) + _ = _
  rw [before_high]
  have u := H.paid.row_prefix k
  have v := H.paid.row_prefix (min k (b+1))
  have t := D.high_count H.cuts k
  have o := before_mono (Y.rows D.book) (min_le_left k (b+1))
  omega

include H in
lemma goal_prefix (k : ℕ) :
    (before (Y.cols D.book) k:ℤ) + before (Y.reservedCols D.book) k =
      psi n q h X long (min b (max a (k-1))) - psi n q h X long a := by
  rw [← Nat.cast_add,H.paid.col_prefix,D.goal_count H.cuts]

lemma low_goal (k : ℕ) :
    before H.axes.lowGoal k = min (before (Y.cols D.book) k) (before H.axes.lowRod (q+2)) :=
  Y.low_cols_prefix D.book a k

lemma high_goal (k : ℕ) :
    before H.axes.highGoal k = before (Y.cols D.book) k - before H.axes.lowRod (q+2) :=
  Y.high_cols_prefix D.book a k

lemma low_mass (ha : a ≤ q+1) :
    (before H.axes.lowRod (q+2):ℤ) + before (Y.reservedRows D.book) (a+1) =
      -psi n q h X long a := by
  have z := H.low_prefix (q+2)
  rw [min_eq_right (by omega),min_eq_right (by omega)] at z
  exact z

lemma high_mass (hb : b ≤ q+1) (hh : h ≤ q) :
    (before H.axes.highRod (q+2):ℤ) + before (Y.reservedRows D.book) (q+2) =
      (before (Y.reservedRows D.book) (b+1):ℤ) + psi n q h X long b := by
  have z := H.high_prefix (q+2)
  rw [min_eq_right (by omega),max_eq_left (by omega),
    D.psi_end (i:=q+2-1) (by omega),trailing,if_neg (by omega),Nat.cast_zero,sub_zero] at z
  exact z

end Sorted

end Furedi.Outer.Design
