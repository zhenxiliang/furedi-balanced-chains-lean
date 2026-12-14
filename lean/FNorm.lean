import FWalk
import Mathlib.Data.Real.Sqrt

/-! Short-walk concentration by distance shells, without counting words
up to a permutation of their letters. -/
open Finset BooleanExtensions Real
open scoped Classical
noncomputable section
namespace Furedi
set_option maxHeartbeats 1200000
variable {n r t : ℕ} {x y z : Cube n}

theorem scaled_next (x z : Cube n) (h : y ∈ near r x) (t : ℕ) :
    (√(n:ℝ))^(t+1+gap x z) ≤
      (√(n:ℝ))^(t+gap y z) * (1 + if gap y z < gap x z then (n:ℝ) else 0) := by
  rcases gap_next h z with e|e
  · rw [if_neg (by omega : ¬gap y z < gap x z),add_zero,mul_one,
      show t+1+gap x z = t+gap y z by omega]
  rw [if_pos (by omega : gap y z < gap x z),show t+1+gap x z=t+gap y z+2 by omega,
    pow_add,sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (by positivity)

theorem walk_decay (h : Central n r) (hx : x ∈ nodes n r) (z : Cube n)
    (ht : t ≤ 4) : walk r t x z * (√(n:ℝ))^(t+gap x z) ≤ 32^t := by
  induction t generalizing x with
  | zero =>
    by_cases ex : x=z
    · simp [ex,walk,gap,gapset]
    simp [ex,walk]
  | succ t ih =>
    by_cases zero : walk r (t+1) x z = 0
    · rw [zero,zero_mul]; positivity
    have g : gap x z ≤ 4 := (walk_dist zero).trans ht
    have v := (gap_less x z r).trans g
    have u : (((near r x).filter fun y => gap y z < gap x z).card:ℝ) ≤ 4 := by exact_mod_cast v
    have row (y : Cube n) (hy : y ∈ near r x) :
        walk r t y z * (√(n:ℝ))^(t+1+gap x z) ≤ 32^t *
          (1 + if gap y z < gap x z then (n:ℝ) else 0) := by
      apply (mul_le_mul_of_nonneg_left (scaled_next x z hy t) (walk_nn r t y z)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih (near_target hy) (by omega)) (by split <;> positivity)
    rw [walk,kernel_sum,div_mul_eq_mul_div,div_le_iff₀ (deg_pos h.lt hx),sum_mul]
    apply (sum_le_sum row).trans
    rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change deg r x + _ ≤ _
    have := h.deg hx
    nlinarith [deg_nn r x]

theorem l2_bound (h : Central n r) (hx : x ∈ nodes n r) (ht : t ≤ 4) :
    ∑ z, (walk r t x z)^2 ≤ (2:ℝ)^44 / (n:ℝ)^t := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr h.pos
  let T (j : ℕ) := univ.filter fun z => gap x z = j
  have one j (z) (hz : z ∈ T j) :
      (walk r t x z)^2 ≤ (32:ℝ)^(2*t)/(n:ℝ)^(t+j) := by
    rw [le_div_iff₀ (by positivity)]
    have b := pow_le_pow_left₀ (mul_nonneg (walk_nn _ _ _ _) (by positivity)) (walk_decay h hx z ht) 2
    rw [mul_pow,← pow_mul,Nat.mul_comm (t+gap x z),pow_mul,sq_sqrt (by positivity),
      (mem_filter.mp hz).2,← pow_mul,Nat.mul_comm t] at b
    exact b
  have each (j) : ∑ z ∈ T j, (walk r t x z)^2 ≤ 32^(2*t)/(n:ℝ)^t := by
    apply (sum_le_card_nsmul _ _ _ (one j)).trans
    rw [nsmul_eq_mul]
    have le : ((T j).card:ℝ) ≤ (n:ℝ)^j := by exact_mod_cast sphere_card x j
    apply le_trans (mul_le_mul_of_nonneg_right le (by positivity))
    rw [pow_add]
    apply le_of_eq
    field_simp
    ring
  have s : ∑ z, (walk r t x z)^2 = ∑ j ∈ range (t+1), ∑ z ∈ T j, (walk r t x z)^2 := by
    simp only [T,sum_filter]
    rw [sum_comm (s:=range (t+1))]
    refine sum_congr rfl ?_
    intro z _
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i ne
      have p : walk r t x z = 0 :=
        Classical.byContradiction fun e => ne (mem_range.mpr (Nat.lt_succ_of_le (walk_dist e)))
      rw [p]; norm_num
  rw [s]
  apply (sum_le_card_nsmul _ _ _ (fun j _ => each j)).trans
  rw [nsmul_eq_mul,card_range,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have a : ((t+1:ℕ):ℝ) ≤ 5 := by exact_mod_cast (by omega : t+1 ≤ 5)
  have b := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) (show 2*t ≤ 8 by omega)
  exact (mul_le_mul a b (by positivity) (by norm_num)).trans (by norm_num)

end Furedi
