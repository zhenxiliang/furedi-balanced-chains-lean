import HGPaid

/-! The two turning points and the split of the remaining columns.
The signs are weak, so zero classes may occur on either side of a cut. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {a b l : ℕ} {A : Book n m q h long M U} {Y : Reserve h}

structure Turns (A : Book n m q h long M U) (a b : ℕ) : Prop where
  ordered : a ≤ b
  low : ∀ i, i ≤ a → A.targets i ≤ rods n q i
  middle : ∀ i, a < i → i ≤ b → rods n q i ≤ A.targets i
  high : ∀ i, b < i → A.targets i ≤ rods n q i

structure Sorted (Y : Reserve h) (A : Book n m q h long M U) (a b : ℕ) : Prop where
  mid : q ≤ n/2
  setup : Y.Good q
  paid : Paid Y A
  cuts : Turns A a b

lemma before_low (f : ℕ → ℕ) (a k : ℕ) :
    before (fun i => if i ≤ a then f i else 0) k = before f (min k (a+1)) := by
  unfold before
  rw [← sum_filter]
  have e : (range k).filter (fun i => i ≤ a) = range (min k (a+1)) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e]

lemma before_high (f : ℕ → ℕ) (b k : ℕ) :
    before (fun i => if b < i then f i else 0) k =
      before f k - before f (min k (b+1)) := by
  have e : before (fun i => if b < i then f i else 0) k +
      before (fun i => if i ≤ b then f i else 0) k = before f k := by
    rw [← before_plus]
    apply sum_congr rfl
    intro i _
    dsimp only
    split_ifs <;> omega
  rw [before_low] at e
  omega

namespace Reserve
variable (Y : Reserve h) (A : Book n m q h long M U)

def lowRows (a i : ℕ) := if i ≤ a then Y.rows A i else 0
def highRows (b i : ℕ) := if b < i then Y.rows A i else 0
def lowCount (a : ℕ) := before (Y.lowRows A a) (q+2)
def lowCols (a : ℕ) := takeFrom (Y.cols A) (Y.lowCount A a)
def highCols (a i : ℕ) := Y.cols A i - Y.lowCols A a i

lemma cols_split (a i : ℕ) : Y.lowCols A a i + Y.highCols A a i = Y.cols A i :=
  Nat.add_sub_of_le (min_le_left _ _)

lemma low_cols_prefix (a k : ℕ) :
    before (Y.lowCols A a) k = min (before (Y.cols A) k) (Y.lowCount A a) :=
  takeFrom_sum _ _ _

lemma high_cols_prefix (a k : ℕ) :
    before (Y.highCols A a) k = before (Y.cols A) k - Y.lowCount A a := by
  have e : before (Y.lowCols A a) k + before (Y.highCols A a) k = before (Y.cols A) k := by
    rw [← before_plus]
    exact sum_congr rfl (fun i _ => Y.cols_split A a i)
  rw [Y.low_cols_prefix] at e
  omega

lemma low_rows_end (a : ℕ) (hi : q+2 ≤ i) : Y.lowRows A a i = 0 := by
  rw [lowRows,Y.rows_end A hi];simp

lemma high_rows_end (b : ℕ) (hi : q+2 ≤ i) : Y.highRows A b i = 0 := by
  rw [highRows,Y.rows_end A hi];simp

lemma low_cols_end (a : ℕ) (hi : h+2 ≤ i) : Y.lowCols A a i = 0 := by
  have e := Y.cols_split A a i
  rw [Y.cols_end A hi] at e
  omega

lemma high_cols_end (a : ℕ) (hi : h+2 ≤ i) : Y.highCols A a i = 0 := by
  have e := Y.cols_split A a i
  rw [Y.cols_end A hi] at e
  omega

end Reserve

namespace Sorted
variable (H : Sorted Y A a b)
include H

lemma rows_split (i : ℕ) : Y.lowRows A a i + Y.highRows A b i = Y.rows A i := by
  have h := H.cuts
  have o := h.ordered
  by_cases e : i ≤ a
  · rw [Reserve.lowRows,if_pos e,Reserve.highRows,if_neg (by omega),add_zero]
  by_cases p : b < i
  · rw [Reserve.lowRows,if_neg e,Reserve.highRows,if_pos p,zero_add]
  have z := h.middle i (by omega) (by omega)
  rw [Reserve.lowRows,if_neg e,Reserve.highRows,if_neg p,
    Reserve.rows,Book.rawRows,Nat.sub_eq_zero_of_le z,Nat.zero_sub,add_zero]

lemma rows_prefix (k : ℕ) :
    before (Y.lowRows A a) k + before (Y.highRows A b) k = before (Y.rows A) k := by
  rw [← before_plus]
  exact sum_congr rfl (fun i _ => H.rows_split i)

lemma lower_total : before (Y.lowRows A a) (q+2) = before (Y.lowCols A a) (h+2) := by
  rw [Y.low_cols_prefix,← H.paid.balance H.mid H.setup,← H.rows_prefix,Reserve.lowCount]
  omega

lemma upper_total : before (Y.highRows A b) (q+2) = before (Y.highCols A a) (h+2) := by
  rw [Y.high_cols_prefix,← H.paid.balance H.mid H.setup,← H.rows_prefix,Reserve.lowCount]
  omega

lemma cols_active (hi : 0 < Y.cols A i) : a < i ∧ i ≤ b := by
  unfold Reserve.cols Book.rawCols at hi
  exact ⟨lt_of_not_ge (fun e => by have := H.cuts.low i e; omega),
    le_of_not_gt (fun e => by have := H.cuts.high i e; omega)⟩

lemma lower_pair (ho : 0 < overlap (Y.lowRows A a) (Y.lowCols A a) i l) :
    i ≤ a ∧ a < l ∧ l ≤ b := by
  obtain ⟨hi,hl,_⟩ := overlap_pos.mp ho
  unfold Reserve.lowRows at hi
  have := Y.cols_split A a l
  exact ⟨by split at hi <;> omega,H.cols_active (by omega)⟩

lemma upper_pair (ho : 0 < overlap (Y.highRows A b) (Y.highCols A a) i l) :
    b < i ∧ a < l ∧ l ≤ b := by
  obtain ⟨hi,hl,_⟩ := overlap_pos.mp ho
  unfold Reserve.highRows at hi
  have := Y.cols_split A a l
  exact ⟨by split at hi <;> omega,H.cols_active (by omega)⟩

end Sorted

end Furedi.Outer.Design
