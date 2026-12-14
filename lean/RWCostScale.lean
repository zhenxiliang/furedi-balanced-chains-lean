import EXFarDefs

/-!
# Binomial bounds for a single rank with a large moving group

Only integer tests on the endpoint ranks and group mass will be needed.
Use the same reciprocal roots as the far-jump estimate. The three
numerical comparisons are made at 124 and scale to all larger ranks.
-/
namespace Furedi.ExactFlow
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {n u r v k B a : ℕ} {w C : ℝ}

/-- A one-sided criterion for the direct transfers in the finite tables.
The last condition puts the source level well away from the point at
which both binomial factors could approach their far boundaries. -/
structure SingleZone (n u r : ℕ) : Prop where
  base : 124 ≤ u
  dual : 124 ≤ n - (u+1)
  low : 44*n ≤ 100*u
  high : 44*n ≤ 100*(n-(u+1))
  gap : r + 4 ≤ u
  start : 20 ≤ r
  endGap : r + 20 ≤ n-(u+1) ∨ n-(u+1) + 20 ≤ r

namespace SingleZone

lemma mass_pos (hB : 64*W n ≤ B*n^2) : 0 < B := by
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,zero_mul] at hB
  have := width_pos n
  omega

def load (n r B : ℕ) : ℝ := √(dose n * n.choose r / B)

lemma load_nonneg (n r B : ℕ) : 0 ≤ load n r B := sqrt_nonneg _

lemma load_sq (n r B : ℕ) : load n r B ^ 2 = dose n * n.choose r / B := by
  rw [load,sq_sqrt]
  exact div_nonneg (mul_nonneg (dose_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma load_bound (r : ℕ) (hB : 64*W n ≤ B*n^2) :
    load n r B ^ 2 ≤ (17/640) * (n:ℝ)^3 := by
  have h : 64*(n.choose r:ℝ) ≤ B*(n:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left 64 (Nat.choose_le_middle r n)).trans hB
  rw [load_sq,dose,div_le_iff₀ (Nat.cast_pos.mpr (mass_pos hB))]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

private lemma power_bound (hb : 124 ≤ u) (hz : 44*n ≤ 100*u)
    (ha : a ≤ k) (hk : k ≤ 124)
    (he : ((100/44 : ℝ) * 124)^a ≤ C * (124:ℕ).choose k) :
    (n:ℝ)^a ≤ C * u.choose k := by
  have hz' : 44*(n:ℝ) ≤ 100*u := by exact_mod_cast hz
  have hz'' : (n:ℝ) ≤ 100/44*u := by linarith only [hz']
  refine (pow_le_pow_left₀ (by positivity) hz'' a).trans ?_
  rw [mul_pow,mul_comm,← le_div_iff₀ (by positivity),mul_div_right_comm]
  apply choose_scaled hb ha hk
  rw [mul_pow,mul_comm] at he
  simpa only [Nat.cast_ofNat,mul_div_right_comm] using
    (le_div_iff₀ (show (0:ℝ) < (100/44)^a by positivity)).mpr he

lemma four (hb : 124 ≤ u) (hz : 44*n ≤ 100*u) (hw : 0 ≤ w)
    (hs : w^2 ≤ (17/640) * (n:ℝ)^3) : w * invRoot u 4 ≤ 13/50 := by
  have h := power_bound (k := 4) (a := 3) (C := (13/50)^2/(17/640))
    hb hz (by norm_num) (by norm_num) (by
      norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial])
  apply invRoot_bound (by omega) hw (by norm_num)
  linarith only [h,hs]

lemma five (hb : 124 ≤ u) (hz : 44*n ≤ 100*u) (hw : 0 ≤ w)
    (hs : w^2 ≤ (17/640) * (n:ℝ)^3) : w * invRoot u 5 ≤ 11/200 := by
  have h := power_bound (k := 5) (a := 3) (C := (11/200)^2/(17/640))
    hb hz (by norm_num) (by norm_num) (by
      norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial])
  apply invRoot_bound (by omega) hw (by norm_num)
  linarith only [h,hs]

lemma ten (hb : 124 ≤ u) (hz : 44*n ≤ 100*u) (hw : 0 ≤ w)
    (hs : w^2 ≤ (17/640) * (n:ℝ)^3) : (n:ℝ) * w * invRoot u 10 ≤ 1/50 := by
  have h := power_bound (k := 10) (a := 5) (C := (1/50)^2/(17/640))
    hb hz (by norm_num) (by norm_num) (by
      norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial])
  apply invRoot_bound (by omega) (by positivity) (by norm_num)
  linarith only [h,mul_le_mul_of_nonneg_left hs (sq_nonneg (n:ℝ))]

lemma one (hb : 124 ≤ u) : invRoot u 1 ≤ 1/10 := by
  have h : (u:ℝ)^0 * invRoot u 1 ≤ 1/10 := by
    apply invRoot_scaled hb (by norm_num) (by norm_num) (by norm_num)
    norm_num
  simpa using h

end SingleZone
end
end Furedi.ExactFlow
