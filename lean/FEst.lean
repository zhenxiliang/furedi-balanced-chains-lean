import FNorm
import UScale

/-! Uniform tolerances for the concentration and cut comparison arguments. -/
open Real Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi
variable {n r : ℕ} {p q : ℝ}
set_option maxHeartbeats 1500000

def tiny : ℝ := 1/2^26
def invEta (n : ℕ) := (scale n)^12
def tol (n k : ℕ) : ℝ := if k=3 then tiny / n else tiny

theorem tiny_pos : 0 < tiny := by unfold tiny;norm_num
theorem tiny_half : tiny < 1/2 := by unfold tiny;norm_num

theorem scale_big (hn : U.Big n) : (2:ℝ)^10 ≤ scale n := hn.root
theorem scale_pow (hn : U.Big n) : scale n ^ 32 = (n:ℝ) := hn.root_pow

theorem inv_pos (hn : U.Big n) : 0 < invEta n := by
  have := scale_big hn
  unfold invEta
  positivity

theorem inv_ge (hn : U.Big n) : 1 ≤ invEta n :=
  one_le_pow₀ (by linarith [scale_big hn] : 1 ≤ scale n)

theorem inv_le (hn : U.Big n) : invEta n ≤ (n:ℝ) := by
  rw [←scale_pow hn,invEta]
  exact pow_le_pow_right₀ (by linarith [scale_big hn]) (by decide)

theorem inv_of_eta (hn : U.Big n) (hp : eta n ≤ p) : 1 / p ≤ invEta n := by
  have pp := hn.e_pos.trans_le hp
  rw [div_le_iff₀ pp]
  exact (div_le_iff₀' (inv_pos hn)).mp hp

theorem norm_bound (hn : U.Big n) (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ invEta n) :
    |x-1| ≤ invEta n := by
  rw [abs_le]
  constructor <;> linarith [inv_ge hn]

theorem tol_pos (hn : U.Big n) (t) : 0 < tol n t := by
  have := hn.pos
  have := tiny_pos
  unfold tol
  split <;> positivity

theorem arithmetic (hn : U.Big n) :
    1000 * log n * (invEta n ^ 2 * (4/(n:ℝ))) ≤ tiny^2 := by
  have h := scale_big hn
  have t : 0 < scale n := by linarith
  have e : log n ≤ 32 * scale n := by
    rw [← scale_pow hn,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos t]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 1000)) (by positivity))
  have c : (1000:ℝ)*32*4*2^52 ≤ (scale n)^7 := by
    exact le_trans (by norm_num : (1000:ℝ)*32*4*2^52 ≤ (2^10)^7)
      (pow_le_pow_left₀ (by positivity) h 7)
  rw [← scale_pow hn,invEta,tiny]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (scale n)^25)]

theorem error_est (hn : U.Big n) {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ 3) :
    1000 * log n * ((invEta n)^4 * (2^44/(n:ℝ)^(k+1))) ≤ (tol n k)^2 := by
  have nn : (1:ℝ) ≤ n := by linarith [hn.real]
  have u : 1000 * log n * ((invEta n)^4 * (2^44/(n:ℝ)^2)) ≤ tiny^2 := by
    have h := scale_big hn
    have t : 0 < scale n := by linarith
    have e : log n ≤ 32 * scale n := by
      rw [←scale_pow hn,log_pow]
      push_cast
      linarith [log_le_sub_one_of_pos t]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 1000)) (by positivity))
    have c : (1000:ℝ)*32*2^44*2^52 ≤ (scale n)^15 := by
      exact le_trans (by norm_num : (1000:ℝ)*32*2^44*2^52 ≤ (2^10)^15)
        (pow_le_pow_left₀ (by positivity) h 15)
    rw [←scale_pow hn,invEta,tiny]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (scale n)^49)]
  unfold tol
  split
  · rename_i eq
    subst k
    rw [div_pow]
    calc
      _ = (1000 * log n * ((invEta n)^4 * (2^44/(n:ℝ)^2))) / (n:ℝ)^2 := by
        field_simp
        ring_nf
        all_goals simp
      _ ≤ _ := div_le_div_of_nonneg_right u (by positivity)
  · apply le_trans _ u
    have p : 0 ≤ 1000 * log n := mul_nonneg (by norm_num) (log_nonneg nn)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ nn (show 2 ≤ k+1 by omega))) (by positivity)) p

theorem tiny_scale : (2:ℝ)^24 * tiny < 1 := by unfold tiny;norm_num
end Furedi

