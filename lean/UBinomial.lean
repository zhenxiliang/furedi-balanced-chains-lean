import UScale

/-! Binomial estimates obtained by telescoping the consecutive-rank identity. -/
open Finset
noncomputable section
namespace Furedi.U
variable [Target]

variable {n i j : ℕ}

omit [Target] in
/-- Over an interval on the increasing half of the row, the coefficients
increase by at least the sum of the first odd numbers times the initial
coefficient divided by n. -/
lemma gap (hij : i ≤ j) (hj : j ≤ n/2) :
    ((j:ℝ)-i)^2 * x n i ≤ n * (x n j - x n i) := by
  induction hij using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    have hlow := x_mono (Nat.le_succ i) (hi.trans_le hj)
    have hi1 : (i:ℝ)+1 ≤ n := by exact_mod_cast (by omega : i+1 ≤ n)
    have hj2 : 2*(j:ℝ) ≤ n := by exact_mod_cast (by omega : 2*j ≤ n)
    have a := mul_le_mul_of_nonneg_right hi1 (sub_nonneg.mpr hlow)
    have b := mul_le_mul_of_nonneg_right hj2 (x_nonneg n i)
    have c := mul_le_mul_of_nonneg_left hlow (sq_nonneg ((j:ℝ)-(i+1:ℝ)))
    push_cast at ih
    linarith only [x_ratio (by omega : i ≤ n), a, b, c, ih]

omit [Target] in
lemma fold (hj : j ≤ n) : min j (n-j) ≤ n/2 ∧ x n (min j (n-j)) = x n j := by
  refine ⟨by omega, ?_⟩
  rcases min_choice j (n-j) with e|e
  · rw [e]
  · rw [e, x_sym hj]

lemma mid_gap (hj : j ≤ n) :
    ((↑(n/2:ℕ):ℝ)-↑(min j (n-j)))^2 * x n j ≤ n * (w n - x n j) := by
  have e := gap (fold hj).1 le_rfl
  rw [(fold hj).2] at e
  exact e.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (x_mid n) le_rfl) (Nat.cast_nonneg n))

/-- A fixed small global bound on the absolute increase suffices near
both ends. The choice of constants also covers very short prefixes. -/
lemma Big.smooth (hn : Big n) (hj : j ≤ n) :
    x n (j+1) ≤ x n j + w n / 10^18 := by
  have hw := w_pos n
  have hp := hn.pos
  have hratio := x_ratio hj
  by_cases h : x n (j+1) ≤ w n / 10^18
  · linarith [x_nonneg n j]
  by_cases hi : j+1 ≤ n/2
  · let t : ℝ := (↑(n/2:ℕ):ℝ) - ((j:ℝ)+1)
    have hg : t^2 * x n (j+1) ≤ n * (w n - x n (j+1)) := by
      have h₀ := gap hi le_rfl
      have h₁ := h₀.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub (x_mid n) le_rfl) (Nat.cast_nonneg n))
      simpa only [Nat.cast_add, Nat.cast_one, t] using h₁
    have ht : t ≤ (n:ℝ)/10^20 := by
      by_contra! bad
      have hs : (n:ℝ) * 10^18 ≤ t^2 := by
        have hz := mul_le_mul_of_nonneg_right hn.real hp.le
        have ht2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n/10^20) bad.le 2
        rw [div_pow, div_le_iff₀ (by positivity)] at ht2
        linarith only [ht2, hz, hp]
      have hxx := x_nonneg n (j+1)
      have hf := mul_le_mul_of_nonneg_right hs hxx
      have h1 := mul_nonneg hp.le hxx
      have h2 := mul_lt_mul_of_pos_left (lt_of_not_ge h) hp
      linarith only [hg, hf, h1, h2]
    have hb : (n:ℝ) ≤ 2*(↑(n/2:ℕ):ℝ)+1 := by
      exact_mod_cast (by omega : n ≤ 2*(n/2)+1)
    have hd : (n:ℝ)-2*(j:ℝ)-1 ≤ (n:ℝ)/(2*10^18) := by
      dsimp [t] at ht
      linarith [hn.real]
    have hj' : 2*((j:ℝ)+1) ≤ n := by exact_mod_cast (by omega : 2*(j+1) ≤ n)
    have hp' : 0 < (n:ℝ)-j := by linarith
    apply le_of_mul_le_mul_left _ hp'
    have hu := mul_le_mul_of_nonneg_left (x_le n (j+1))
      (show 0 ≤ (n:ℝ)/(2*10^18) by positivity)
    linarith only [hratio, hu, mul_le_mul_of_nonneg_right hd (x_nonneg n (j+1)),
      mul_le_mul_of_nonneg_right (show (n:ℝ) / 2 ≤ n-j by linarith) hw.le]
  · have hb : (n:ℝ) ≤ 2*(j:ℝ)+1 := by exact_mod_cast (by omega : n ≤ 2*j+1)
    have hx : x n (j+1) ≤ x n j := by
      apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
      rw [hratio]
      exact mul_le_mul_of_nonneg_left (by linarith) (x_nonneg n j)
    linarith

lemma Big.mass (hn : Big n) (hj : j ≤ n) (c : ℕ) :
    (c:ℝ)*x n j ≤ S n j + (c:ℝ)^2 * (w n / 10^18) := by
  induction c generalizing j with
  | zero => simpa using S_nonneg n j
  | succ c ih =>
    have ht : 1 ≤ w n / 10^18 := by linarith [hn.w_large]
    have hn0 : 0 ≤ (c:ℝ) := by positivity
    cases j with
    | zero =>
      rw [S_zero, show x n 0 = 1 by simp [x]]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg ((c:ℝ)+1))]
    | succ j =>
      rw [S_add]
      push_cast
      have hc := mul_le_mul_of_nonneg_left (hn.smooth (by omega : j ≤ n))
        (show 0 ≤ (c:ℝ)+1 by positivity)
      linarith only [hc, ih (by omega : j ≤ n),
        mul_nonneg hn0 (show 0 ≤ w n / 10^18 by linarith)]

lemma Big.tail (hn : Big n) (hj : j ≤ n)
    (h : S n j ≤ 10 * w n ∨ S n (n+1) - S n (j+1) ≤ 10 * w n) :
    x n j ≤ w n / 10^6 := by
  rcases h with h|h
  · have hm := hn.mass hj (10^8)
    push_cast at hm
    linarith [w_pos n]
  · have hm := hn.mass (show n-j ≤ n by omega) (10^8)
    rw [x_sym hj] at hm
    push_cast at hm
    have hs := S_sym (show j+1 ≤ n+1 by omega)
    rw [show n+1-(j+1) = n-j by omega] at hs
    linarith [w_pos n]

end Furedi.U
