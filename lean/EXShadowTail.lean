import EXWidth
import EXTail

/-! Uniform upper bound for all seven far diagonals together. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private lemma choose_prefix_six (hj : 54 ≤ j) :
    ∑ b ∈ range 7, j.choose b ≤ 2 * j.choose 6 := by
  have a := sum_le_card_nsmul (range 6) (fun b => j.choose b) (j.choose 5)
    (fun b hb => Route.choose_left (by rw [mem_range] at hb;omega) (by omega))
  rw [card_range,smul_eq_mul] at a
  have e : j.choose 6 * 6 = j.choose 5 * (j-5) := Nat.choose_succ_right_eq j 5
  have p := Nat.mul_le_mul_left (j.choose 5) (show 36 ≤ j-5 by omega)
  rw [sum_range_succ]
  omega

private lemma choose_six_growth (hj : 54 ≤ j) :
    (j+1) * (j+1).choose 6 ≤ 2 * (j * j.choose 6) := by
  have e : (j+1)^2 ≤ 2*j*(j+1-6) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 54+d+1-6=49+d by omega]
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < j+1-6 by omega)
  rw [mul_assoc,← Nat.choose_mul_succ_eq]
  calc
    _ = (j+1)^2 * j.choose 6 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right (j.choose 6) e).trans_eq (by ring)

private lemma choose_six_decay (hj : 54 ≤ j) :
    224 * (j * j.choose 6) * 500000 ≤ 9 * 2^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  | succ j hj ih =>
    rw [pow_succ]
    have e := choose_six_growth hj
    omega

namespace ShadowZone

lemma sqrt_bound (h : ShadowZone n u) : √(n:ℝ) ≤ 2 * (u+1:ℝ) / 9 := by
  have a : (53:ℝ) ≤ u := by exact_mod_cast h.u_min
  rw [sqrt_le_iff]
  exact ⟨by positivity,by nlinarith only [h.n_le,a,mul_self_le_mul_self (by norm_num) a,
    mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) u)]⟩

theorem seven_diagonals (h : ShadowZone n u) :
    7 * ((2:ℝ)^(n-(u+1)) * (∑ b ∈ range 7, ((u+1).choose b:ℝ))) / n.choose u ≤
      2/1000000 := by
  have hu := h.lt
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have p : (0:ℝ) < n.choose u := Nat.cast_pos.mpr (Nat.choose_pos hu.le)
  have hj : 54 ≤ u+1 := by have := h.u_min;omega
  have a : ∑ b ∈ range 7, ((u+1).choose b:ℝ) ≤ 2 * ((u+1).choose 6:ℝ) := by
    exact_mod_cast choose_prefix_six hj
  have b : 224 * ((u+1:ℝ) * (u+1).choose 6) * 500000 ≤ 9 * (2:ℝ)^(u+1) := by
    exact_mod_cast choose_six_decay hj
  rw [div_le_iff₀ p]
  apply le_of_mul_le_mul_right _ (show 0 < 8*√(n:ℝ) by positivity)
  calc
    _ ≤ 7 * ((2:ℝ)^(n-(u+1)) * (2 * ((u+1).choose 6:ℝ))) *
        (8*(2*(u+1:ℝ)/9)) := by
      gcongr
      exact h.sqrt_bound
    _ ≤ (2/1000000) * ((2:ℝ)^(n-(u+1)) * 2^(u+1)) := by
      linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ (2:ℝ)^(n-(u+1)) by positivity)]
    _ = (2/1000000) * (2:ℝ)^n := by rw [← pow_add,Nat.sub_add_cancel hu]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h.volume (show (0:ℝ) ≤ 2/1000000 by norm_num)).trans_eq
      (by ring)

theorem tail_bound (h : ShadowZone n u) :
    (∑ r ∈ range (u+1), ∑ i ∈ (range (min r (n-(u+1)))).filter
      (fun i => u ≤ u+1-r+i+6), (tail n u r i:ℝ) / n.choose u) ≤ 2/1000000 := by
  simp_rw [← sum_div]
  apply le_trans _ h.seven_diagonals
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast tail_far h.lt 6

end ShadowZone

end Furedi.ExactFlow
