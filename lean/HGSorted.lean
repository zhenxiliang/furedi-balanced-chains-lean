import HGTurns

/-! Ordinary allocation as two independently sorted couplings. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {a b l : ℕ} {A : Book n m q h long M U} {Y : Reserve h}
namespace Sorted
variable (H : Sorted Y A a b)

private lemma tied_row (i : ℕ) :
    (∑ l ∈ range (h+2), if i=l then A.tied i else 0) = A.tied i := by
  rw [sum_ite_eq]
  split
  · rfl
  rename_i e
  rw [mem_range] at e
  rw [Book.tied,A.targets_zero i (by omega)]
  simp

private lemma tied_col (l : ℕ) :
    (∑ i ∈ range (q+2), if i=l then A.tied i else 0) = A.tied l := by
  rw [sum_ite_eq']
  split
  · rfl
  rename_i e
  rw [mem_range] at e
  rw [Book.tied,rods_end n (by omega)]
  simp

def flow : Flow Y A where
  flow i l := (if i=l then A.tied i else 0) +
    overlap (Y.lowRows A a) (Y.lowCols A a) i l + overlap (Y.highRows A b) (Y.highCols A a) i l
  row i := by
    rw [sum_add_distrib,sum_add_distrib,tied_row,
      overlap_row H.lower_total (fun _ => Y.low_rows_end A a),
      overlap_row H.upper_total (fun _ => Y.high_rows_end A b),
      add_assoc (A.tied i),H.rows_split,H.paid.row_margin]
  col l := by
    rw [sum_add_distrib,sum_add_distrib,tied_col,
      overlap_col H.lower_total (fun _ => Y.low_cols_end A a),
      overlap_col H.upper_total (fun _ => Y.high_cols_end A a),
      add_assoc (A.tied l),Y.cols_split,H.paid.col_margin]

lemma cells (i l : ℕ) :
    H.flow.flow i l = (if i=l then A.tied i else 0) +
      overlap (Y.lowRows A a) (Y.lowCols A a) i l +
      overlap (Y.highRows A b) (Y.highCols A a) i l := rfl

lemma low_cell (i l : ℕ) :
    (if i < l then H.flow.flow i l else 0) = overlap (Y.lowRows A a) (Y.lowCols A a) i l := by
  have g := H.upper_pair (i:=i) (l:=l)
  have f := H.lower_pair (i:=i) (l:=l)
  rw [H.cells]
  split_ifs <;> omega

lemma high_cell (i l : ℕ) :
    (if l < i then H.flow.flow i l else 0) = overlap (Y.highRows A b) (Y.highCols A a) i l := by
  have g := H.upper_pair (i:=i) (l:=l)
  have f := H.lower_pair (i:=i) (l:=l)
  rw [H.cells]
  split_ifs <;> omega

def axes : Axes H.flow where
  lowRod := Y.lowRows A a
  lowGoal := Y.lowCols A a
  highRod := Y.highRows A b
  highGoal := Y.highCols A a
  low_cell := H.low_cell
  high_cell := H.high_cell
  low_total := H.lower_total
  high_total := H.upper_total
  lowRod_end _ := Y.low_rows_end A a
  highRod_end _ := Y.high_rows_end A b
  lowGoal_end _ := Y.low_cols_end A a
  highGoal_end _ := Y.high_cols_end A a

theorem ordered : H.flow.Ordered := H.axes.ordered

lemma lower_support (hi : 0 < H.flow.flow i l) (hlt : i < l) :
    i ≤ a ∧ a < l ∧ l ≤ b := by
  apply H.lower_pair
  rw [← H.low_cell,if_pos hlt]
  exact hi

lemma upper_support (hi : 0 < H.flow.flow i l) (hlt : l < i) :
    b < i ∧ a < l ∧ l ≤ b := by
  apply H.upper_pair
  rw [← H.high_cell,if_pos hlt]
  exact hi

lemma low_point (hi : 0 < H.flow.flow i l) (hlt : i < l) :
    ∃ x, before H.axes.lowRod i ≤ x ∧ x < before H.axes.lowRod (i+1) ∧
      before H.axes.lowGoal l ≤ x ∧ x < before H.axes.lowGoal (l+1) := by
  apply overlap_iff.mp
  rw [← H.axes.low_cell,if_pos hlt]
  exact hi

lemma high_point (hi : 0 < H.flow.flow i l) (hlt : l < i) :
    ∃ x, before H.axes.highRod i ≤ x ∧ x < before H.axes.highRod (i+1) ∧
      before H.axes.highGoal l ≤ x ∧ x < before H.axes.highGoal (l+1) := by
  apply overlap_iff.mp
  rw [← H.axes.high_cell,if_pos hlt]
  exact hi

end Sorted

end Furedi.Outer.Design
