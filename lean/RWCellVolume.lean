import RWCells

/-! Weighted double counting of the common cell widths, followed by
the lower and upper estimates for arbitrary nonnegative integer loads. -/
namespace Furedi.Outer.Design.Grid
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {G : Grid} {f g : ℕ → ℕ} {n m i l e : ℕ}

def volume (f g : ℕ → ℕ) (n m : ℕ) (load : ℕ → ℕ → ℕ) :=
  ∑ i ∈ range n, ∑ l ∈ range m, overlap f g i l * load i l

namespace Valid
variable (H : G.Valid f g n m)
include H

lemma weighted (load : ℕ → ℕ → ℕ) :
    (∑ e ∈ range G.N, ∑ i ∈ range n, ∑ l ∈ range m, G.part f g e i l * load i l) =
      G.S * volume f g n m load := by
  rw [sum_comm,volume,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [← sum_mul,H.split_size (mem_range.mp hi) l]
  ring

lemma lower_le (small : Box → ℕ) (load : ℕ → ℕ → ℕ)
    (hb : ∀ (B : Box) i l, B.Holds i l → small B ≤ load i l) :
    G.lower small ≤ G.S*volume f g n m load := by
  rw [← H.weighted]
  apply sum_le_sum
  intro e he
  split
  next hf =>
    rw [← H.cell_full (mem_range.mp he) hf,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sum_mul]
    apply sum_le_sum
    intro l hl
    by_cases hz : G.part f g e i l = 0
    · simp [hz]
    exact Nat.mul_le_mul_left _ (hb _ i l
      (H.inside (mem_range.mp he) (mem_range.mp hi) (mem_range.mp hl) (Nat.pos_of_ne_zero hz)).2)
  exact Nat.zero_le _

lemma le_upper (large : Box → ℕ) (load : ℕ → ℕ → ℕ)
    (hb : ∀ (B : Box) i l, B.Holds i l → load i l ≤ large B) :
    G.S*volume f g n m load ≤ G.upper large := by
  rw [← H.weighted]
  apply sum_le_sum
  intro e he
  refine le_trans ?_ (Nat.mul_le_mul_right _ (H.cell_le e))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [sum_mul]
  apply sum_le_sum
  intro l hl
  by_cases hz : G.part f g e i l = 0
  · simp [hz]
  exact Nat.mul_le_mul_left _ (hb _ i l
    (H.inside (mem_range.mp he) (mem_range.mp hi) (mem_range.mp hl) (Nat.pos_of_ne_zero hz)).2)

lemma before_low (x : ℕ) :
    G.beforeLow x ≤ G.S * volume f g n m (fun i l => if l-i < x then l-i else 0) := by
  apply H.lower_le
  intro B i l hb
  unfold Box.Holds at hb
  simp only [Box.lowMin,Box.lowMax]
  split_ifs <;> omega

lemma through_low (x : ℕ) :
    G.S * volume f g n m (fun i l => if l-i ≤ x then l-i else 0) ≤ G.throughLow x := by
  apply H.le_upper
  intro B i l hb
  unfold Box.Holds at hb
  simp only [Box.lowMin,Box.lowMax]
  split_ifs <;> omega

lemma before_high (x : ℕ) :
    G.S * volume f g n m (fun i l => if i < x then i-l else 0) ≤ G.beforeHigh x := by
  apply H.le_upper
  intro B i l hb
  unfold Box.Holds at hb
  simp only [Box.highMax]
  split_ifs <;> omega

lemma through_high (x : ℕ) :
    G.throughHigh x ≤ G.S * volume f g n m (fun i l => if l ≤ x then i-l else 0) := by
  apply H.lower_le
  intro B i l hb
  unfold Box.Holds at hb
  simp only [Box.highMin]
  split_ifs <;> omega

end Valid
end
end Furedi.Outer.Design.Grid
