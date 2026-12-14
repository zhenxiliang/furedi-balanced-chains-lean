import DWScale

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

/-! Integer approximations to exp(-x) by repeated squaring. All numerical
tests can be evaluated by the kernel using only nonnegative integers. -/
namespace Round

def scale : ℕ := 10^18
def steps : ℕ := 26

def real (x : ℕ) : ℝ := (x:ℝ) / (scale:ℝ)

lemma sp : 0 < (scale:ℝ) := by norm_num [scale]
lemma nn (a : ℕ) : 0 ≤ real a := div_nonneg (Nat.cast_nonneg _) sp.le

def roll (u : ℕ) : ℕ → ℕ → ℕ
| 0, a => a
| k+1,a => roll u k (a*a/scale+u)

def firstLow (p q : ℕ) := (scale*q-scale*p)/q
def firstHigh (p q : ℕ) := scale*q/(q+p)+1
def lower (p q : ℕ) := roll 0 steps (firstLow p (q*2^steps))
def upper (p q : ℕ) := roll 1 steps (firstHigh p (q*2^steps))

lemma below (p q : ℕ) (hq : 0<q) :
    real (firstLow p q) ≤ exp (-(p:ℝ)/q) := by
  have a : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have b := sp
  unfold firstLow real
  rcases le_or_gt p q with h|h
  · apply le_trans _ (add_one_le_exp _)
    rw [div_le_iff₀ b]
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_sub (Nat.mul_le_mul_left scale h), Nat.cast_mul,Nat.cast_mul]
    field_simp
    exact le_of_eq (by ring)
  rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left scale h.le)]
  simp [(exp_pos _).le]

lemma above (p q : ℕ) (hq : 0<q) :
    exp (-(p:ℝ)/q) ≤ real (firstHigh p q) := by
  have a : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have b := sp
  have v := mul_le_mul_of_nonneg_left (add_one_le_exp ((p:ℝ)/q)) (exp_pos (-p/q)).le
  rw [←exp_add,neg_div,neg_add_cancel,exp_zero] at v
  unfold real firstHigh
  apply le_trans (b:= (q:ℝ)/(q+p))
  · rw [le_div_iff₀ (by positivity)]
    have k := mul_le_mul_of_nonneg_right v a.le
    rw [←neg_div] at k
    field_simp at k
    linarith only [k]
  rw [div_le_div_iff₀ (by positivity) b,Nat.cast_add,Nat.cast_one,mul_comm (q:ℝ)]
  exact_mod_cast (Nat.lt_mul_div_succ (scale*q) (show 0<q+p by omega)).le.trans_eq
    (Nat.mul_comm _ _)

lemma sq_low (a : ℕ) : real (a*a/scale+0) ≤ (real a)^2 := by
  unfold real
  rw [Nat.add_zero,div_pow]
  refine (div_le_div_of_nonneg_right Nat.cast_div_le sp.le).trans_eq ?_
  rw [Nat.cast_mul,div_div,sq,sq]

lemma sq_high (a : ℕ) : (real a)^2 ≤ real (a*a/scale+1) := by
  have b := sp
  unfold real
  rw [div_pow,sq (scale:ℝ),←div_div,div_le_div_iff_of_pos_right b,div_le_iff₀ b,sq]
  exact_mod_cast ((Nat.lt_mul_div_succ (a*a) (show 0<scale by decide)).le.trans_eq
    (Nat.mul_comm _ _))

lemma roll_low (l a : ℕ) {x : ℝ} (v : real a ≤ exp x) :
    real (roll 0 l a) ≤ exp x ^ (2^l : ℕ) := by
  induction l generalizing a x with
  | zero => simpa only [roll,pow_zero,pow_one] using v
  | succ l ih =>
    rw [roll,pow_succ',pow_mul,← exp_nat_mul]
    apply ih
    rw [exp_nat_mul]
    exact (sq_low _).trans (pow_le_pow_left₀ (nn _) v _)

lemma roll_high (l a : ℕ) {x : ℝ} (v : exp x ≤ real a) :
    exp x ^ (2^l : ℕ) ≤ real (roll 1 l a) := by
  induction l generalizing a x with
  | zero => simpa only [roll,pow_zero,pow_one] using v
  | succ l ih =>
    rw [roll,pow_succ',pow_mul,← exp_nat_mul]
    apply ih
    rw [exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le v _).trans (sq_high _)

lemma rescale (p q : ℕ) (hq : 0<q) :
    exp (-(p:ℝ)/((q*2^steps:ℕ):ℝ)) ^ (2^steps:ℕ) = exp (-(p:ℝ)/q) := by
  have t : (0:ℝ)<↑(2^steps:ℕ) := by positivity
  rw [←exp_nat_mul,Nat.cast_mul]
  congr 1
  field_simp
  ring

theorem valid (p q : ℕ) (hq : 0<q) :
    real (lower p q) ≤ exp (-(p:ℝ)/q) ∧ exp (-(p:ℝ)/q) ≤ real (upper p q) := by
  rw [←rescale p q hq]
  exact ⟨roll_low _ _ (below _ _ (by positivity)),roll_high _ _ (above _ _ (by positivity))⟩

end Round

end
end Furedi.Outer.Design
