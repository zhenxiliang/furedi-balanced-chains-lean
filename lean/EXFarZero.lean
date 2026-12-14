import EXFarDecay
import EXFarConstants

/-! The vertex contribution and the small remainders in the edge estimates. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace FarZone

private lemma spare (h : FarZone n u) {a : ℕ} (hb : b ≤ u) (hk : a+b < k) :
    (n:ℝ)^a / n^k ≤ (1/3000) * invRoot u b ^ 2 := by
  have hn : (3000:ℝ) ≤ n := by exact_mod_cast h.dim
  have hn' : (1:ℝ) ≤ n := by linarith only [hn]
  have hp : (0:ℝ) < u.choose b := Nat.cast_pos.mpr (Nat.choose_pos hb)
  have lo : 1/(n:ℝ)^b ≤ invRoot u b ^ 2 := by
    rw [invRoot_sq]
    apply one_div_le_one_div_of_le hp
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h.lt.le b)
  apply le_trans _ (mul_le_mul_of_nonneg_left lo (show (0:ℝ) ≤ 1/3000 by norm_num))
  have e := pow_le_pow_right₀ hn' (show a+b+1 ≤ k from hk)
  rw [pow_succ,pow_add] at e
  have p := h.n_pos
  rw [div_mul_div_comm,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ e
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hn (by positivity))

lemma spare_one (h : FarZone n u) :
    (n:ℝ)^2 * (2/(n:ℝ)^20) ≤ (3/100)*invRoot u 4 := by
  have hu := h.u_min
  have a := h.spare (a:=2) (b:=4) (k:=20) (by omega) (by norm_num)
  have b := invRoot_sq_le (n:=u) (k:=4) (by omega)
  rw [show (n:ℝ)^2 * (2/(n:ℝ)^20) = 2*((n:ℝ)^2 / n^20) by ring]
  linarith only [a,b,invRoot_nonneg u 4]

lemma spare_two (h : FarZone n u) :
    (n:ℝ)^2 * (1/(n:ℝ)^40) ≤ (9/10)*invRoot u 5 ^ 2 := by
  have hu := h.u_min
  have a := h.spare (a:=2) (b:=5) (k:=40) (by omega) (by norm_num)
  rw [← mul_div_assoc,mul_one]
  linarith only [a,sq_nonneg (invRoot u 5)]

private lemma low_vertex (h : FarZone n u) :
    (∑ r ∈ range (u/2+1), rankRatio n r * invRoot u r ^ 2) ≤
      (1/100)*invRoot u 4 ^ 2 := by
  have hu := h.u_min
  have a := h.spare (a:=0) (b:=4) (k:=20) (by omega) (by norm_num)
  rw [pow_zero] at a
  apply le_trans _ (h.small_rank_sum.trans (a.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/3000 ≤ 1/100) (sq_nonneg _))))
  apply sum_le_sum
  intro r hr
  rw [mem_range] at hr
  exact mul_le_of_le_one_right (rankRatio_nonneg _ _)
    ((invRoot_sq_le (by omega)).trans (invRoot_le_one (by omega)))

private lemma high_vertex (h : FarZone n u) :
    (∑ r ∈ Ico (u/2+1) (u-4+1), rankRatio n r * invRoot u r ^ 2) ≤
      (1027/1000)*invRoot u 4 ^ 2 := by
  have hu := h.u_min
  apply le_trans (sum_le_sum (fun r _ =>
    mul_le_of_le_one_left (sq_nonneg (invRoot u r)) (rankRatio_le_one n r)))
  rw [show u/2+1 = u+1-(u-u/2) by omega,show u-4+1 = u+1-4 by omega,
    sum_reflect (fun r => invRoot u r ^ 2) (by omega) (by omega)
      (fun r hr => by dsimp only;rw [invRoot_symm hr]),
    ← sum_Ico_consecutive _ (by norm_num : 4 ≤ 6) (by omega)]
  apply le_trans _ (zero_central h.u_min)
  apply add_le_add
  · norm_num [sum_Ico_eq_sum_range,sum_range_succ]
  · apply sum_middle (sq_nonneg _) _ (by omega)
    intro r hr
    rw [mem_Ico] at hr
    exact pow_le_pow_left₀ (invRoot_nonneg _ _) (invRoot_middle hr.1 (by omega)) _

theorem zero_norm (h : FarZone n u) :
    rankNorm n (range (u-4+1)) (invRoot u) ≤ (102/100)*invRoot u 4 := by
  have hu := h.u_min
  rw [rankNorm,sqrt_le_iff,← sum_range_add_sum_Ico _ (show u/2+1 ≤ u-4+1 by omega)]
  refine ⟨mul_nonneg (by norm_num) (invRoot_nonneg _ _),?_⟩
  linarith only [h.low_vertex,h.high_vertex,sq_nonneg (invRoot u 4)]

end FarZone

end Furedi.ExactFlow
