import EXIncidence

/-!
# The two marginals of the signed correction

The output is zero at every source, and the input reproduces the density
change at every target. These identities are linear in arbitrary real
masses, including on the rank adjacent to the target.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
set_option maxHeartbeats 800000

lemma card_mul_avg (S : Finset (Cube n)) (m : Cube n → ℝ) :
    S.card * avg S m = ∑ x ∈ S, m x := by
  by_cases h : S.card = 0
  · simp [card_eq_zero.mp h]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)

lemma shell_zero (r : ℕ) (y : Cube n) : shell r 0 y = y.powersetCard r := by
  ext x
  simp [mem_powersetCard,sdiff_eq_empty_iff_subset,and_comm]

/-- The sum of all shell means with their natural multiplicities. -/
lemma sum_shell_avg (hy : y.card = u+1) (r : ℕ) (m : Cube n → ℝ) :
    (∑ x ∈ lev n r, avg (shell r (x \ y).card y) m) = ∑ x ∈ lev n r, m x := by
  rw [← shell_partition hy r (fun x => avg (shell r (x \ y).card y) m),
    ← shell_partition hy r m]
  apply sum_congr rfl
  intro d _
  rw [sum_congr rfl (g:=fun _ => avg (shell r d y) m)
      (fun x hx => by rw [(mem_shell.mp hx).2]),sum_const,nsmul_eq_mul,card_mul_avg]

/-- A finite summation by parts. Interchanging the sums leaves a telescoping
sum of length exactly |x ∖ y| for each x. -/
lemma telescope (hy : y.card = u+1) (r : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (min r (n-(u+1))), (tail n u r i:ℝ) * (f i - f (i+1))) =
      ∑ x ∈ lev n r, (f 0 - f (x \ y).card) := by
  have e (i) : (tail n u r i:ℝ) * (f i - f (i+1)) =
      ∑ x ∈ lev n r, if i < (x \ y).card then f i - f (i+1) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,tail_eq_card hy]
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have b := outside_bound x y
  rw [in_lev.mp hx,hy] at b
  have c : (range (min r (n-(u+1)))).filter (fun i => i < (x \ y).card) =
      range (x \ y).card := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,c,sum_range_sub']

lemma shell_difference (hy : y.card = u+1) (r : ℕ) (m : Cube n → ℝ) :
    (∑ i ∈ range (min r (n-(u+1))), (tail n u r i:ℝ) *
       (avg (shell r i y) m - avg (shell r (i+1) y) m)) =
      n.choose r * (avg (y.powersetCard r) m - avg (lev n r) m) := by
  rw [telescope hy r (fun i => avg (shell r i y) m),
    sum_sub_distrib,sum_shell_avg hy,sum_const,nsmul_eq_mul,shell_zero,
    ← lev_card,mul_sub,card_mul_avg]

theorem correction_out (hz : z.card = u) (B : ℝ) (m : Cube n → ℝ) :
    ∑ y ∈ upper u z, correction u B m z y = 0 := by
  unfold correction
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_sum,avg_test_out hz (mem_range.mp hi) (Nat.le_of_lt_succ (mem_range.mp hr)),
    mul_zero]

theorem correction_in (hy : y.card = u+1) (B : ℝ) (m : Cube n → ℝ) :
    ∑ z ∈ lower u y, correction u B m z y = y.card * delta u B m y := by
  unfold correction delta
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]
  trans y.card / B * ∑ i ∈ range (min r (n-(u+1))), (tail n u r i:ℝ) *
    (avg (shell r i y) m - avg (shell r (i+1) y) m)
  · rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← mul_sum,avg_test_in hy (mem_range.mp hi) (Nat.le_of_lt_succ (mem_range.mp hr))]
    ring
  rw [shell_difference hy]
  ring

lemma avg_predecessors (hy : y.card = u+1) (hr : r ≤ u) (m : Cube n → ℝ) :
    ∑ z ∈ lower u y, avg (z.powersetCard r) m = y.card * avg (y.powersetCard r) m := by
  rw [sum_lower_erase hy]
  apply sum_avg (a:=u.choose r) (b:=y.card-r) (Nat.choose_pos hr)
  · rw [card_powersetCard,hy]
    exact Nat.choose_pos (by omega)
  · intro a ha
    rw [card_powersetCard,card_erase_of_mem ha,hy,Nat.add_sub_cancel]
  · intro a _ x hx
    obtain ⟨s,h⟩ := mem_powersetCard.mp hx
    exact mem_powersetCard.mpr ⟨s.trans (erase_subset _ _),h⟩
  · intro x hx
    obtain ⟨s,h⟩ := mem_powersetCard.mp hx
    have e : (y.filter fun a => x ∈ (y.erase a).powersetCard r) = y \ x := by
      ext a
      simp [mem_powersetCard,subset_erase,s,h]
    rw [e,card_sdiff s,h]

theorem delta_in (hy : y.card = u+1) (B : ℝ) (m : Cube n → ℝ) :
    ∑ z ∈ lower u y, delta u B m z = y.card * delta u B m y := by
  unfold delta
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [← mul_sum,sum_sub_distrib,avg_predecessors hy (Nat.le_of_lt_succ (mem_range.mp hr)),
    sum_const,nsmul_eq_mul,lower_card hy,← hy]
  ring

theorem correction_balance (hy : y.card = u+1) (B : ℝ) (m : Cube n → ℝ) :
    ∑ z ∈ lower u y, (delta u B m z - correction u B m z y) = 0 := by
  rw [sum_sub_distrib,delta_in hy,correction_in hy,sub_self]

end Furedi.ExactFlow
