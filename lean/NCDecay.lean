import NCRare

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

lemma log_two : log 2 ≤ 695/1000 := by
  rw [←exp_le_exp,exp_log (by norm_num : (0:ℝ)<2)]
  exact exp_small_rational 256 (by norm_num) (by norm_num) (by decide)

lemma inductive_exp {c t : ℝ} (ha : 0<a) (inc : (k:ℝ) ≤ a*t)
    (base : (a:ℝ)^k ≤ c*exp (t*a)) (hn : a≤n) :
    (n:ℝ)^k ≤ c*exp (t*n) := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n h ih =>
    have an : (a:ℝ)≤n := by exact_mod_cast h
    have pn := ap.trans_le an
    have z := (div_le_iff₀' ap).mpr inc
    have kt := (div_le_div_of_nonneg_left (Nat.cast_nonneg k) ap an).trans z
    have step : ((n:ℝ)+1)^k ≤ n^k * exp t := by
      have m : (n:ℝ)+1 ≤ n * exp (1/(n:ℝ)) := by
        have v := mul_le_mul_of_nonneg_left (add_one_le_exp (1/(n:ℝ))) pn.le
        rw [mul_add,mul_one,mul_div_cancel₀ _ pn.ne',add_comm] at v
        exact v
      refine (pow_le_pow_left₀ (by positivity) m k).trans ?_
      rw [mul_pow,←exp_nat_mul,←mul_div_assoc,mul_one]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr kt) (by positivity)
    rw [Nat.cast_succ,mul_add,mul_one,exp_add,←mul_assoc]
    exact step.trans (mul_le_mul_of_nonneg_right ih (exp_pos t).le)

lemma exp_step (j : ℕ) (x : ℝ) :
    (27/10:ℝ)^j * ((x-j)+1) ≤ exp x := by
  have r := mul_le_mul_of_nonneg_left (add_one_le_exp (x-j))
    (show 0≤(27/10:ℝ)^j by positivity)
  refine r.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) exp_lower j) (exp_pos _).le).trans_eq ?_)
  rw [←exp_nat_mul,mul_one,←exp_add,add_sub_cancel]

lemma shadow_volume (hn : 121≤n) :
    (n:ℝ)^3*(2:ℝ)^n * exp (-(82*(n:ℝ)/100)) ≤ 54/100 ∧
    (n:ℝ)*(2:ℝ)^n * exp (-(76*(n:ℝ)/100)) ≤ 7/100 := by
  have b := mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg n)
  have e : (2:ℝ)^n = exp ((n:ℝ)*log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  rw [e,mul_assoc,←exp_add,mul_assoc (n:ℝ),←exp_add]
  have d := inductive_exp (k:=3) (c:=54/100) (t:=125/1000) (by decide : 0<121)
    (by norm_num) (by refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (exp_step 15 _) (by norm_num));norm_num) hn
  have f := inductive_exp (k:=1) (c:=7/100) (t:=65/1000) (by decide : 0<121)
    (by norm_num) (by refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (exp_step 7 _) (by norm_num));norm_num) hn
  rw [pow_one] at f
  constructor
  · rw [←le_div_iff₀ (exp_pos _),div_eq_mul_inv,←exp_neg]
    exact d.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [b])) (by norm_num))
  rw [←le_div_iff₀ (exp_pos _),div_eq_mul_inv,←exp_neg]
  exact f.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [b])) (by norm_num))

lemma far_volume (hn : 279≤n) :
    (n:ℝ)^6*(2:ℝ)^n * exp (-(85*(n:ℝ)/100)) ≤ 1/5000 := by
  have b := mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg n)
  have e : (2:ℝ)^n = exp ((n:ℝ)*log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  rw [e,mul_assoc,←exp_add]
  have d := inductive_exp (k:=6) (c:=1/5000) (t:=155/1000) (by decide : 0<279)
    (by norm_num) (by refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (exp_step 43 _) (by norm_num));norm_num) hn
  rw [←le_div_iff₀ (exp_pos _),div_eq_mul_inv,←exp_neg]
  exact d.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [b])) (by norm_num))

end
end Furedi.Concentration
