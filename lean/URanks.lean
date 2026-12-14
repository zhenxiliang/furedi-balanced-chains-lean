import UBinomial

/-! Only the middle third may need to be split. -/
open Finset
noncomputable section
namespace Furedi.U
variable [Target]

variable {n i j : ℕ}

omit [Target] in
lemma Big.gap_scale (hn : Big n) (hij : 20*i + n ≤ 20*j) (hj : j ≤ n/2) :
    (n:ℝ) * x n i ≤ 400 * x n j := by
  have ha : 20*(i:ℝ)+n ≤ 20*(j:ℝ) := by exact_mod_cast hij
  have hb := pow_le_pow_left₀ hn.pos.le (show (n:ℝ) ≤ 20*((j:ℝ)-i) by linarith) 2
  apply le_of_mul_le_mul_left _ hn.pos
  linarith only [gap (by omega : i ≤ j) hj, mul_le_mul_of_nonneg_right hb (x_nonneg n i),
    mul_nonneg hn.pos.le (x_nonneg n i)]

lemma Big.left (hn : Big n) (hj : 3*j < n) : S n (j+1) ≤ w n / 1000 := by
  have ha := hn.nat
  have hm : S n (j+1) ≤ (n:ℝ) * x n j := by
    calc
      _ ≤ ∑ _i ∈ range (j+1), x n j := sum_le_sum
        (fun i hi => x_mono (by have := mem_range.mp hi; omega) (by omega))
      _ = ((j:ℝ)+1)*x n j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : j+1 ≤ n)) (x_nonneg n j)
  let b := 2*n/5
  have hb := hn.gap_scale (by dsimp [b]; omega : 20*j + n ≤ 20*b)
    (by dsimp [b]; omega : b ≤ n/2)
  have hc := hn.gap_scale (by dsimp [b]; omega : 20*b + n ≤ 20*(n/2)) le_rfl
  linarith only [hm, hb, hc, x_mid n, mul_le_mul_of_nonneg_right hn.real (x_nonneg n b), x_nonneg n b]

lemma Big.right (hn : Big n) (hj : j ≤ n) (h : 2*n < 3*j) :
    S n (n+1) - S n j ≤ w n / 1000 := by
  have hs := S_sym (by omega : j ≤ n+1)
  rw [show n+1-j = n-j+1 by omega] at hs
  linarith [hn.left (by omega : 3*(n-j)<n)]

def Middle (n j : ℕ) : Prop := n ≤ 3*j ∧ 3*j ≤ 2*n

lemma Big.middle (hn : Big n) (hj : j ≤ n)
    (hl : w n/1000 < S n (j+1)) (hr : w n/1000 < S n (n+1) - S n j) :
    Middle n j :=
  ⟨le_of_not_gt (fun h => not_lt_of_ge (hn.left h) hl),
    le_of_not_gt (fun h => not_lt_of_ge (hn.right hj h) hr)⟩

omit [Target] in
lemma Big.mid_size (hn : Big n) (hm : Middle n j) : 10^60 ≤ eta n * x n j := by
  have := hn.nat
  unfold Middle at hm
  exact hn.en.trans (mul_le_mul_of_nonneg_left (x_lower (by omega) (by omega)) hn.e_pos.le)

omit [Target] in
lemma Big.adjacent (hn : Big n) (hm : Middle n j) :
    x n (j-1) ≤ 3*x n j ∧ x n (j+1) ≤ 3*x n j := by
  have ha := hn.nat
  unfold Middle at hm
  have h1 : (n:ℝ) ≤ 3*(j:ℝ) := by exact_mod_cast hm.1
  have h2 : 3*(j:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hm.2
  constructor
  · have hr := x_ratio (by omega : j-1 ≤ n)
    rw [show j-1+1=j by omega, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at hr
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)-(j-1:ℝ) by linarith [hn.pos])
    linarith only [hr, mul_le_mul_of_nonneg_left
      (show (j:ℝ)-1+1 ≤ 3*((n:ℝ)-(j-1:ℝ)) by linarith [hn.pos]) (x_nonneg n j)]
  · apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
    rw [x_ratio (by omega : j ≤ n)]
    linarith only [mul_le_mul_of_nonneg_left
      (show (n:ℝ)-j ≤ 3*((j:ℝ)+1) by linarith [hn.pos]) (x_nonneg n j)]

/-- At a cut after the first i ranks absorb small pieces at a scale
depending on both ranks touching that cut. -/
def band (n i : ℕ) : ℝ := 20 * eta n * max (x n (i-1)) (x n i)

lemma Big.band_abs (hn : Big n) (i : ℕ) :
    0 ≤ band n i ∧ band n i ≤ 20 * eta n * w n := by
  have he := hn.e_pos
  unfold band
  constructor
  · exact mul_nonneg (by positivity) ((x_nonneg n i).trans (le_max_right _ _))
  · exact mul_le_mul_of_nonneg_left (max_le (x_le _ _) (x_le _ _)) (by positivity)

lemma Big.band_small (hn : Big n) (i : ℕ) : band n i ≤ w n / 10^6 := by
  linarith only [(hn.band_abs i).2, mul_le_mul_of_nonneg_right hn.e_le (w_pos n).le, w_pos n]

omit [Target] in
lemma Big.band_lo (hn : Big n) (j : ℕ) :
    20 * eta n * x n j ≤ band n j ∧ 20 * eta n * x n j ≤ band n (j+1) := by
  have he := hn.e_pos
  unfold band
  rw [Nat.add_sub_cancel]
  exact ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity),
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)⟩

omit [Target] in
lemma Big.band_hi (hn : Big n) (hm : Middle n j) :
    band n j ≤ x n j / 10^6 ∧ band n (j+1) ≤ x n j / 10^6 := by
  have he := hn.e_pos
  have hx := x_nonneg n j
  have h1 := (hn.adjacent hm).1
  have h2 := (hn.adjacent hm).2
  have h3 : x n j ≤ 3*x n j := by linarith
  have hb : 20 * eta n * (3*x n j) ≤ x n j / 10^6 := by
    linarith only [hx, mul_le_mul_of_nonneg_right hn.e_le hx]
  unfold band
  rw [Nat.add_sub_cancel]
  exact ⟨(mul_le_mul_of_nonneg_left (max_le h1 h3) (by positivity)).trans hb,
    (mul_le_mul_of_nonneg_left (max_le h3 h2) (by positivity)).trans hb⟩

end Furedi.U
