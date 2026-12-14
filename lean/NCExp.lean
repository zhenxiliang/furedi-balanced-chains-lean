import NCBernstein

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

lemma exp_small_rational {a b : ℝ} (k : ℕ) (lo : 0 ≤ 1 + a / (k:ℝ))
    (bound : b ≤ (1+a / k)^k) (pos : k ≠ 0) : b ≤ exp a := by
  have h := pow_le_pow_left₀ lo (show 1 + a / (k:ℝ) ≤ exp (a / k) by
    simpa only [add_comm] using add_one_le_exp (a / k)) k
  rw [← exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast pos : (k:ℝ) ≠ 0)] at h
  exact bound.trans h

lemma log_lower : 69/100 ≤ log 2 := by
  have h : (1:ℝ)/2 ≤ exp (-(69/100)) :=
    exp_small_rational 128 (by norm_num) (by norm_num) (by decide)
  rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)] at h
  rw [←exp_le_exp,exp_log (by norm_num : (0:ℝ)<2)]
  exact h.trans_eq (by norm_num)

lemma log_upper : log 2 ≤ 7/10 := by
  rw [←exp_le_exp,exp_log (by norm_num : (0:ℝ)<2)]
  exact exp_small_rational 64 (by norm_num) (by norm_num) (by decide)

lemma exp_lower : (27:ℝ)/10 ≤ exp 1 :=
  exp_small_rational 128 (by norm_num) (by norm_num) (by decide)

end
end Furedi.Concentration
