import HGPaid
import RWEnvelope
import HGWeight

/-!
# Accounting for the reserved rods and supplemental volume

Every estimate is uniform in the actual number of small supplemental
jobs. For a rare length that number is strictly smaller than the
periodic reservation. No additional small-length density is assumed.
-/
namespace Furedi.Outer.Design.Reserve
open Finset Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {n m q h d k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

/-- Bounds common to the two choices of reserve lengths. -/
structure Sized (Y : Reserve h) : Prop where
  upper : Y.d₁ < h
  cycle : ∀ d ∈ Y.lengths, Y.C d ≤ 2*h
  special : Y.K₀ ≤ 2*h

lemma high_sized (hh : 10000 ≤ h) : (high h).Sized := by
  refine ⟨by simp only [high]; omega,?_,by simp only [high]; omega⟩
  intro d hd
  simp only [lengths,high,mem_Icc] at hd
  exact (large_cycle hh (d := d) (by omega) (by omega)).2.1.le

lemma middle_sized (hh : 40 ≤ h) : (middle h).Sized := by
  refine ⟨by simp only [middle]; omega,?_,by simp only [middle]; omega⟩
  intro d hd
  simp only [lengths,middle,mem_Icc] at hd
  have h₁ := (middle_cycle hh (d := d) (by omega) (by omega)).2.1
  simp only [middle]
  omega

def bill (Y : Reserve h) (A : Book n m q h long M U) :=
  ∑ d ∈ Y.lengths, (Y.receivers n d + Y.donors n A.additions d)

def pickVolume (Y : Reserve h) (A : Book n m q h long M U) :=
  ∑ d ∈ range (Y.d₁+1), Y.pick A d * d

lemma rare_bound (Y : Reserve h) (A : Book n m q h long M U) (d : ℕ) :
    Y.rare A d ≤ Y.C d * copies n := by
  unfold rare
  split
  · exact Nat.zero_le _
  next hp => exact Nat.le_of_not_ge (fun h => hp (Or.inr h))

lemma pick_bound (Y : Reserve h) (A : Book n m q h long M U) (d : ℕ) :
    Y.pick A d ≤ A.additions d := by
  unfold pick
  split
  · exact Y.reserved_le _ _ _
  exact Nat.zero_le _

lemma row_bill (Y : Reserve h) (A : Book n m q h long M U) (k : ℕ) :
    before (Y.reservedRows A) k ≤ Y.bill A := by
  unfold before reservedRows
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]
  split_ifs <;> omega

lemma col_bill (Y : Reserve h) (A : Book n m q h long M U) (k : ℕ) :
    before (Y.reservedCols A) k ≤ Y.bill A := by
  unfold before reservedCols
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]
  split_ifs <;> omega

namespace Sized
variable (G : Y.Sized) (A : Book n m q h long M U)
include G

lemma card : Y.lengths.card ≤ h := by
  rw [lengths,Nat.card_Icc]
  have := G.upper
  omega

lemma length_le (hd : d ∈ Y.lengths) : d ≤ h :=
  (mem_Icc.mp hd).2.trans G.upper.le

lemma receivers_le (n : ℕ) (hd : d ∈ Y.lengths) : Y.receivers n d ≤ 2*h*copies n := by
  unfold receivers
  split
  · exact Nat.mul_le_mul_right _ (G.cycle _ hd)
  exact Nat.zero_le _

lemma donors_le (hd : d ∈ Y.lengths) : Y.donors n A.additions d ≤ 2*h*copies n := by
  unfold donors
  split
  · exact Nat.mul_le_mul_right _ (by have := G.length_le hd; omega)
  next hp =>
    exact (Nat.le_of_not_ge (fun h => hp (Or.inr h))).trans
      (Nat.mul_le_mul_right _ (G.cycle d hd))

lemma bill_le : Y.bill A ≤ 4*h^2*copies n := by
  calc
    _ ≤ ∑ _ ∈ Y.lengths, 4*h*copies n := by
      apply sum_le_sum
      intro d hd
      exact (Nat.add_le_add (G.receivers_le n hd) (G.donors_le A hd)).trans_eq (by ring)
    _ = Y.lengths.card * (4*h*copies n) := by simp
    _ ≤ h * (4*h*copies n) := Nat.mul_le_mul_right _ G.card
    _ = _ := by ring

lemma rows (k : ℕ) : before (Y.reservedRows A) k ≤ 4*h^2*copies n :=
  (Y.row_bill A k).trans (G.bill_le A)

lemma cols (k : ℕ) : before (Y.reservedCols A) k ≤ 4*h^2*copies n :=
  (Y.col_bill A k).trans (G.bill_le A)

lemma row (i : ℕ) : Y.reservedRows A i ≤ 4*h^2*copies n := by
  have := G.rows A (i+1)
  rw [before_step] at this
  omega

lemma col (i : ℕ) : Y.reservedCols A i ≤ 4*h^2*copies n := by
  have := G.cols A (i+1)
  rw [before_step] at this
  omega

lemma special_volume : Y.specialTotal A ≤ 4*h^3*copies n := by
  calc
    _ ≤ ∑ _ ∈ Y.lengths, 2*h*copies n * (2*h) := by
      apply sum_le_sum
      intro d hd
      exact Nat.mul_le_mul ((Y.rare_bound A d).trans (Nat.mul_le_mul_right _ (G.cycle d hd)))
        ((Nat.sub_le _ _).trans G.special)
    _ = Y.lengths.card * (2*h*copies n * (2*h)) := by simp
    _ ≤ h * (2*h*copies n * (2*h)) := Nat.mul_le_mul_right _ G.card
    _ = _ := by ring

lemma pick_volume : Y.pickVolume A ≤ 2*h^3*copies n := by
  calc
    _ ≤ ∑ _ ∈ range (Y.d₁+1), 2*h*copies n*h := by
      apply sum_le_sum
      intro d hd
      apply Nat.mul_le_mul _ ((mem_range.mp hd).le.trans G.upper)
      rw [pick]
      split
      next he =>
        have hh := Nat.mul_le_mul_right (copies n) (G.cycle d he)
        unfold reservedExtra
        split <;> omega
      exact Nat.zero_le _
    _ = (Y.d₁+1) * (2*h*copies n*h) := by simp
    _ ≤ h * (2*h*copies n*h) := Nat.mul_le_mul_right _ G.upper
    _ = _ := by ring

lemma total_loss : Y.specialTotal A + Y.pickVolume A ≤ 6*h^3*copies n :=
  (Nat.add_le_add (G.special_volume A) (G.pick_volume A)).trans_eq (by ring)

end Sized

end
end Furedi.Outer.Design.Reserve
