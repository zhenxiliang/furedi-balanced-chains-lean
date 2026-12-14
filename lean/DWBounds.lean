import EXWidth

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

/-- The square of the half-volume divided by the odd width. -/
def halfSq (M : ℕ) : ℝ := ((4:ℝ)^M / (2*(M.centralBinom:ℝ)))^2
def adjustment (x a : ℝ) := x + 1/4 + 20/(640*x+a)
def cLo : ℝ := 7853981633/10^10
def cHi : ℝ := 7853981634/10^10

lemma adjust_lower (p : 0≤x) :
    (2*x+1)^2 * adjustment (x+1) 160 ≤ 4*(x+1)^2 * adjustment x 160 := by
  unfold adjustment
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only

lemma adjust_upper (p : 256≤x) :
    4*(x+1)^2 * adjustment x 161 ≤ (2*x+1)^2 * adjustment (x+1) 161 := by
  have t : 0<x := by linarith
  unfold adjustment
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [p]

lemma rate_eq (m : ℕ) :
    (2*(m:ℝ)+1)^2 * halfSq (m+1) = 4*((m:ℝ)+1)^2 * halfSq m := by
  have t := Nat.centralBinom_pos m
  have u := Nat.centralBinom_pos (m+1)
  have v : ((m:ℝ)+1)* ↑((m+1).centralBinom) = 2*(2*(m:ℝ)+1)*m.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold halfSq
  rw [pow_succ]
  field_simp
  linear_combination -16 * ((4:ℝ)^m)^2 * congrArg (· ^ 2) v

lemma anchor : cLo * adjustment 256 160 ≤ halfSq 256 ∧
    halfSq 256 ≤ cHi * adjustment 256 161 := by
  have a : (256:ℕ).centralBinom =
    472553303154964924989004370051186389478210715642481882577328859153566070336566100844650299634054239969857431328433974960326174706663509667348266572071494 := by
    rw [Nat.centralBinom,Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  norm_num [halfSq,adjustment,cLo,cHi,a]

theorem ratio_sandwich (hm : 256 ≤ M) :
    cLo * adjustment M 160 ≤ halfSq M ∧ halfSq M ≤ cHi * adjustment M 161 := by
  induction M,hm using Nat.le_induction with
  | base => simpa only [Nat.cast_ofNat] using anchor
  | succ m hm ih =>
    have h0 := Nat.cast_nonneg (α:=ℝ) m
    have h1 : (256:ℝ) ≤ m := by exact_mod_cast hm
    have l := adjust_lower h0
    have u := adjust_upper h1
    rw [Nat.cast_succ]
    constructor
    · apply le_of_mul_le_mul_left _ (show 0<(2*(m:ℝ)+1)^2 by positivity)
      rw [rate_eq]
      exact le_trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left l
        (show 0 ≤ cLo by norm_num [cLo]))) (le_trans (le_of_eq (by ring))
          (mul_le_mul_of_nonneg_left ih.1 (by positivity)))
    apply le_of_mul_le_mul_left _ (show 0<(2*(m:ℝ)+1)^2 by positivity)
    rw [rate_eq]
    linarith only [mul_le_mul_of_nonneg_left u (show 0≤cHi by norm_num [cHi]),
      mul_le_mul_of_nonneg_left ih.2 (show 0≤4*((m:ℝ)+1)^2 by positivity)]

end
end Furedi.Outer.Design
