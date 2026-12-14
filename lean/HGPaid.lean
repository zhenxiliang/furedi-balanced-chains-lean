import HGAxes
import RWLabels

/-!
# Equal-length cancellation and reserved classes

The capacities of the reserved batches are charged to the positive
parts of the two margins. Their row and column totals agree exactly.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {A : Book n m q h long M U} {Y : Reserve h}

namespace Book
variable (A : Book n m q h long M U)

def tied (i : ℕ) := min (rods n q i) (A.targets i)
def rawRows (i : ℕ) := rods n q i - A.targets i
def rawCols (i : ℕ) := A.targets i - rods n q i

lemma targets_total : before A.targets (h+2) = n.choose q := by
  rw [before,← A.total]
  simp only [targets]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_ite_eq]
  split
  · rfl
  rename_i e
  rw [mem_range] at e
  have h := A.targets_zero _ (by omega : h+2 ≤ (A.main a).len long)
  unfold targets at h
  have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h a (mem_univ _)
  rwa [if_pos rfl,eq_comm] at z

lemma raw_rows_sum (k : ℕ) :
    before A.rawRows k + before A.tied k = before (rods n q) k :=
  before_left (rods n q) A.targets k

lemma raw_cols_sum (k : ℕ) :
    before A.rawCols k + before A.tied k = before A.targets k := by
  unfold rawCols tied
  simp_rw [min_comm (rods n q _) (A.targets _)]
  exact before_left _ _ _

lemma raw_balance (hq : q ≤ n/2) : before A.rawRows (q+2) = before A.rawCols (h+2) := by
  have a := A.raw_rows_sum (q+2)
  have b := A.raw_cols_sum (h+2)
  rw [rods_total hq] at a
  rw [A.targets_total] at b
  have c : before A.tied (max (q+2) (h+2)) = before A.tied (q+2) := by
    apply before_pad _ (le_max_left _ _)
    intro i hi
    rw [tied,rods_end n (by omega),min_eq_left (Nat.zero_le _)]
  have d : before A.tied (max (q+2) (h+2)) = before A.tied (h+2) := by
    apply before_pad _ (le_max_right _ _)
    intro i hi
    rw [tied,A.targets_zero i hi,min_eq_right (Nat.zero_le _)]
  omega

end Book

namespace Reserve
variable (Y : Reserve h) (A : Book n m q h long M U)

def rows (i : ℕ) := A.rawRows i - Y.reservedRows A i
def cols (i : ℕ) := A.rawCols i - Y.reservedCols A i

lemma rows_end (hi : q+2 ≤ i) : Y.rows A i = 0 := by
  rw [rows,Book.rawRows,rods_end n (by omega),Nat.zero_sub,Nat.zero_sub]

lemma cols_end (hi : h+2 ≤ i) : Y.cols A i = 0 := by
  rw [cols,Book.rawCols,A.targets_zero i hi,Nat.zero_sub,Nat.zero_sub]

lemma reserved_balance (G : Y.Good q) :
    before (Y.reservedRows A) (q+2) = before (Y.reservedCols A) (h+2) := by
  unfold before reservedRows reservedCols
  rw [sum_comm,sum_comm (s:=range (h+2))]
  apply sum_congr rfl
  intro d hd
  have a := G.top
  have b := G.small
  have c := G.space
  have e := G.fitted
  have j := (mem_Icc.mp hd).2
  have f : Y.donorLength n A.additions d ≤ q+1 := by
    unfold donorLength
    split
    · exact (G.strips d hd).2.1
    exact G.fitted
  have k : Y.I < q+2 := by
    have := G.rare
    omega
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq,sum_ite_eq,sum_ite_eq]
  simp only [mem_range,if_pos k,if_pos (show Y.donorLength n A.additions d < q+2 by omega),
    if_pos (show Y.I+d < h+2 by omega),if_pos (show Y.J < h+2 by omega)]

end Reserve

structure Paid (Y : Reserve h) (A : Book n m q h long M U) : Prop where
  row : ∀ i, Y.reservedRows A i ≤ A.rawRows i
  col : ∀ i, Y.reservedCols A i ≤ A.rawCols i

namespace Paid
variable (P : Paid Y A)
include P

lemma row_prefix (k : ℕ) :
    before (Y.rows A) k + before (Y.reservedRows A) k = before A.rawRows k := by
  rw [← before_plus]
  apply sum_congr rfl
  intro i _
  exact Nat.sub_add_cancel (P.row i)

lemma col_prefix (k : ℕ) :
    before (Y.cols A) k + before (Y.reservedCols A) k = before A.rawCols k := by
  rw [← before_plus]
  apply sum_congr rfl
  intro i _
  exact Nat.sub_add_cancel (P.col i)

lemma balance (hq : q ≤ n/2) (G : Y.Good q) :
    before (Y.rows A) (q+2) = before (Y.cols A) (h+2) := by
  have a := P.row_prefix (q+2)
  have b := P.col_prefix (h+2)
  have c := A.raw_balance hq
  have d := Y.reserved_balance A G
  omega

lemma row_margin (i : ℕ) : A.tied i + Y.rows A i + Y.reservedRows A i = rods n q i := by
  rw [add_assoc,Reserve.rows,Nat.sub_add_cancel (P.row i),Book.tied,Book.rawRows]
  omega

lemma col_margin (i : ℕ) : A.tied i + Y.cols A i + Y.reservedCols A i = A.targets i := by
  rw [add_assoc,Reserve.cols,Nat.sub_add_cancel (P.col i),Book.tied,Book.rawCols]
  omega

end Paid

end Furedi.Outer.Design
