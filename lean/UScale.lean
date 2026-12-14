import FBase
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Elementary estimates for the numerical schedule. All masses are in vertices. -/
noncomputable section
open Finset

namespace Furedi.U
set_option exponentiation.threshold 320
variable [Target]

def Big (n : ℕ) : Prop := 2 ^ 320 ≤ n

variable {n i j : ℕ}

omit [Target] in
lemma Big.nat (hn : Big n) : 10 ^ 60 ≤ n := by
  unfold Big at hn
  apply le_trans (show 10 ^ 60 ≤ (2 : ℕ) ^ 200 by norm_num)
  apply le_trans _ hn
  apply Nat.pow_le_pow_right <;> decide

omit [Target] in
lemma Big.real (hn : Big n) : (10 : ℝ) ^ 60 ≤ n := by exact_mod_cast hn.nat

omit [Target] in
lemma Big.pos (hn : Big n) : (0 : ℝ) < n := by linarith [hn.real]

omit [Target] in
lemma Big.root (hn : Big n) : (2 : ℝ)^10 ≤ (n : ℝ)^((1 : ℝ) / 32) := by
  have h : ((2 : ℕ)^10)^32 ≤ n := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by decide : 10*32 ≤ 320)).trans hn
  apply le_of_pow_le_pow_left₀ (n := 32) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), show (1 : ℝ) / 32 * (↑(32 : ℕ) : ℝ) = 1
      by norm_num, Real.rpow_one]
  exact_mod_cast h

omit [Target] in
lemma Big.root_pow (hn : Big n) : ((n : ℝ)^((1 : ℝ) / 32))^32 = n := by
  rw [← Real.rpow_mul_natCast hn.pos.le, show (1 : ℝ) / 32 * (↑(32 : ℕ) : ℝ) = 1
      by norm_num, Real.rpow_one]

omit [Target] in
lemma Big.e_pos (hn : Big n) : 0 < eta n := by
  have := hn.pos
  unfold eta scale
  positivity

omit [Target] in
lemma Big.e_le (hn : Big n) : eta n ≤ 1 / 10 ^ 34 := by
  unfold eta scale
  apply one_div_le_one_div_of_le (by norm_num)
  exact (show (10:ℝ)^34 ≤ (2^10)^12 by norm_num).trans
    (pow_le_pow_left₀ (by positivity) hn.root _)

omit [Target] in
lemma Big.en (hn : Big n) : (10 : ℝ)^60 ≤ eta n * n := by
  let z := (n : ℝ)^((1 : ℝ) / 32)
  have hp : 0 < z := by dsimp [z]; linarith [hn.root]
  have hz : z^32 = n := hn.root_pow
  change _ ≤ 1 / z^12 * (n:ℝ)
  rw [←hz,show 1 / z^12 * z^32 = z^20 by field_simp;ring]
  exact (show (10:ℝ)^60 ≤ (2^10)^20 by norm_num).trans
    (pow_le_pow_left₀ (by positivity) hn.root _)

omit [Target] in
lemma Big.cubic (hn : Big n) : (n : ℝ) * (eta n)^3 ≤ 1 / 2^40 := by
  let z := (n : ℝ)^((1 : ℝ) / 32)
  have hp : 0 < z := by dsimp [z]; linarith [hn.root]
  have hz : z^32 = n := hn.root_pow
  change (n : ℝ) * (1 / z^12)^3 ≤ _
  rw [←hz,show z^32*(1/z^12)^3 = 1/z^4 by field_simp;ring]
  exact one_div_le_one_div_of_le (by norm_num)
    ((show (2:ℝ)^40 ≤ (2^10)^4 by norm_num).trans (pow_le_pow_left₀ (by positivity) hn.root _))

def x (n j : ℕ) : ℝ := n.choose j

def w (n : ℕ) : ℝ := M n

def S (n j : ℕ) : ℝ := ∑ i ∈ range j, x n i

omit [Target] in
@[simp] lemma S_zero (n : ℕ) : S n 0 = 0 := by simp [S]
omit [Target] in
lemma S_add (n j : ℕ) : S n (j+1) = S n j + x n j := sum_range_succ _ _
omit [Target] in
lemma S_total (n : ℕ) : S n (n+1) = ((2 : ℕ)^n : ℕ) := by
  rw [← Nat.sum_range_choose n, Nat.cast_sum]
  rfl

omit [Target] in
lemma x_nonneg (n j : ℕ) : 0 ≤ x n j := by unfold x; positivity
omit [Target] in
lemma x_pos (hj : j ≤ n) : 0 < x n j := Nat.cast_pos.mpr (Nat.choose_pos hj)
lemma x_le (n j : ℕ) : x n j ≤ w n := Nat.cast_le.mpr ((Nat.choose_le_middle _ _).trans (M_lower n))
lemma x_mid (n : ℕ) : x n (n/2) ≤ w n := x_le _ _
omit [Target] in
lemma x_sym (hj : j ≤ n) : x n (n-j) = x n j := by unfold x; rw [Nat.choose_symm hj]
lemma w_pos (n : ℕ) : 0 < w n := Nat.cast_pos.mpr (M_pos n)
lemma Big.w_le (_hn : Big n) : (n : ℝ) ≤ w n := by
  simpa [x] using x_le n 1

lemma Big.w_large (hn : Big n) : (10 : ℝ)^60 ≤ w n := hn.real.trans hn.w_le

lemma Big.w_quad (hn : Big n) : (n:ℝ)^2 ≤ 4 * w n := by
  have h := (Nat.choose_le_middle 2 n).trans (M_lower n)
  rw [Nat.choose_two_right] at h
  have h1 : n * n ≤ 4 * M n := by
    change n * (n - 1) / 2 ≤ M n at h
    have ha := hn.nat
    have hb : n * (n - 1) + n = n * n := by
      rw [← Nat.mul_succ, show (n - 1).succ = n by omega]
    have hc : n ≤ M n := by exact_mod_cast (show (n:ℝ) ≤ (M n:ℝ) from hn.w_le)
    omega
  rw [sq, w]
  exact_mod_cast (show n * n ≤ 4 * M n from h1)

omit [Target] in
lemma S_mono (n : ℕ) : Monotone (S n) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [S_add]
  linarith [x_nonneg n j]

omit [Target] in
lemma S_nonneg (n j : ℕ) : 0 ≤ S n j := by
  simpa using S_mono n (Nat.zero_le j)

omit [Target] in
lemma S_sym (hj : j ≤ n+1) : S n (n+1-j) + S n j = S n (n+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    specialize ih (by omega)
    nth_rw 1 [show n+1-j = (n-j)+1 by omega, S_add, x_sym (by omega : j ≤ n)] at ih
    rw [show n+1-(j+1) = n-j by omega, S_add]
    linarith

omit [Target] in
lemma x_ratio (hj : j ≤ n) :
    x n (j+1) * ((j:ℝ)+1) = x n j * ((n:ℝ)-j) := by
  unfold x
  rw [← Nat.cast_sub hj]
  exact_mod_cast Nat.choose_succ_right_eq n j

omit [Target] in
lemma x_mono (hij : i ≤ j) (hj : j ≤ n/2) : x n i ≤ x n j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans
      (Nat.cast_le.mpr (Nat.choose_le_succ_of_lt_half_left (by omega)))

omit [Target] in
lemma x_lower (hi : 0 < i) (hi' : i < n) : (n:ℝ) ≤ x n i := by
  by_cases hc : i ≤ n / 2
  · simpa [x] using x_mono hi hc
  · rw [← x_sym hi'.le]
    simpa [x] using x_mono (by omega : 1 ≤ n-i) (by omega : n-i ≤ n/2)

end Furedi.U
