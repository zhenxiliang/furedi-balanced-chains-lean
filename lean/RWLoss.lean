import RWHighPay

/-!
# Effect of the reserved material on cumulative numerical estimates

The exceptional supply and the consumed supplement volume are charged
once each. All bounds hold uniformly over positions of the prefix.
-/
namespace Furedi.Outer.Design
open Finset Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n m q h X d a x : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

namespace Reserve
variable (Y : Reserve h) (A : Book n m q h long M U)

def fullPrefix (x : ℕ) := ∑ d ∈ range (Y.d₁+1), if d < x then A.additions d * d else 0

lemma supplements_le (x : ℕ) : Y.supplements A x ≤ Y.fullPrefix A x := by
  apply sum_le_sum
  intro d _
  split
  · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  exact le_rfl

lemma fullPrefix_le (x : ℕ) :
    Y.fullPrefix A x ≤ Y.supplements A x + Y.pickVolume A := by
  rw [supplements,pickVolume,← sum_add_distrib]
  apply sum_le_sum
  intro d _
  split
  · rw [← Nat.add_mul,left,Nat.sub_add_cancel (Y.pick_bound A d)]
  exact Nat.zero_le _

lemma fullPrefix_upper (x : ℕ) (cap : ∀ d, Y.d₁ < d → A.additions d = 0) :
    Y.fullPrefix A x ≤ A.extraVolume := by
  rw [← A.volume_prefix cap]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact Nat.zero_le _

lemma fullPrefix_total (x : ℕ) (cap : ∀ d, Y.d₁ < d → A.additions d = 0)
    (hx : ∀ d, x ≤ d → A.additions d = 0) :
    Y.fullPrefix A x = A.extraVolume := by
  rw [← A.volume_prefix cap]
  apply sum_congr rfl
  intro d _
  split
  · rfl
  next h => rw [hx d (by omega),zero_mul]

end Reserve

namespace Sizing
variable (s : Sizing n m q h X) (hh : 10000 ≤ h)
include s hh

lemma reservedCount (ht : a ≤ 4*h^2*copies n) :
    (a:ℝ) / W n < 1/25000000 := by
  have he := copies_error hh s.near
  have hs : a ≤ 10*h^2*copies n :=
    ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 10)))
  have hl := (Nat.mul_le_mul_left 25000000 hs).trans_lt he
  have hw : 0 < (W n:ℝ) := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  rw [div_lt_iff₀ hw]
  have hx : 25000000*(a:ℝ) < W n := by exact_mod_cast hl
  linarith only [hx]

lemma reservedRow (A : Book n m q h long M U) (k : ℕ) :
    (before ((Reserve.high h).reservedRows A) k : ℝ) / W n < 1/25000000 :=
  s.reservedCount hh ((Reserve.high_sized hh).rows A k)

lemma reservedCol (A : Book n m q h long M U) (k : ℕ) :
    (before ((Reserve.high h).reservedCols A) k : ℝ) / W n < 1/25000000 :=
  s.reservedCount hh ((Reserve.high_sized hh).cols A k)

lemma reservedVolume (ht : a ≤ 6*h^3*copies n) :
    (a:ℝ) < ((W n:ℝ)*h)/25000000 := by
  have he := Nat.mul_lt_mul_of_pos_right (copies_error hh s.near) (show 0 < h by omega)
  have hl : 25000000*a < W n*h := by
    apply lt_of_le_of_lt _ he
    have hs := Nat.mul_le_mul_left 25000000 ht
    have hi := Nat.mul_le_mul_right (h^3*copies n) (show 6 ≤ 10 by decide)
    nlinarith only [hs,hi]
  rw [lt_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast hl

lemma loss (A : Book n m q h long M U) :
    ((Reserve.high h).specialTotal A:ℝ) + (Reserve.high h).pickVolume A <
      ((W n:ℝ)*h)/25000000 := by
  rw [← Nat.cast_add]
  exact s.reservedVolume hh ((Reserve.high_sized hh).total_loss A)

end Sizing
end
end Furedi.Outer.Design
