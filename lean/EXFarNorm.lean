import EXFarCost

/-! Use Cauchy's inequality with the fixed total mass of the labels.
This step does not require independence between ranks. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {α : Type*} [Fintype α] {X : α → Cube n} {B : ℝ} {S : Finset ℕ}

private lemma split_factor (n r : ℕ) {p : ℝ} (hp : 0 ≤ p) (hB : 0 < B) :
    (n.choose r:ℝ) / B * √(dose n * p) =
      √(dose n * W n / B) * (√(n.choose r * p / B) * √(rankRatio n r)) := by
  have w : (0:ℝ) < W n := Nat.cast_pos.mpr (width_pos _)
  have a := dose_nonneg n
  unfold rankRatio
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow (√(dose n * W n / B)),mul_pow (√(n.choose r * p / B))]
  simp only [sq_sqrt (show 0 ≤ dose n*p by positivity),
    sq_sqrt (show 0 ≤ dose n * W n / B by positivity),
    sq_sqrt (show 0 ≤ (n.choose r:ℝ) * p / B by positivity),
    sq_sqrt (show 0 ≤ (n.choose r:ℝ) / W n by positivity)]
  field_simp
  ring

lemma rank_cauchy (hB : 0 < B) (hp : ∀ r ∈ S, 0 ≤ p r)
    (ht : (∑ r ∈ S, (n.choose r:ℝ) * p r) = B) (f : ℕ → ℝ) :
    (∑ r ∈ S, (n.choose r:ℝ) / B * √(dose n * p r) * f r) ≤
      √(dose n * W n / B) * rankNorm n S f := by
  let a (r) := √(n.choose r * p r / B)
  let b (r) := √(rankRatio n r) * f r
  have sq (r) (hr : r ∈ S) : a r ^ 2 = n.choose r * p r / B := by
    have := hp r hr
    exact sq_sqrt (by positivity)
  have sa : ∑ r ∈ S, a r ^ 2 = 1 := by
    rw [sum_congr rfl sq,← sum_div,ht,div_self hB.ne']
  have sb : √(∑ r ∈ S, b r ^ 2) = rankNorm n S f := by
    unfold rankNorm
    congr 1
    apply sum_congr rfl
    intro r _
    rw [show b r = √(rankRatio n r) * f r by rfl,mul_pow,sq_sqrt (rankRatio_nonneg _ _)]
  have c := Real.sum_mul_le_sqrt_mul_sqrt S a b
  rw [sa,sb,sqrt_one,one_mul] at c
  apply le_trans _ (mul_le_mul_of_nonneg_left c (sqrt_nonneg _))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro r hr
  rw [split_factor n r (hp r hr) hB]
  unfold a b
  ring

lemma rank_cost_norm (hB : 0 < B) (hp : ∀ r ∈ S, 0 ≤ p r)
    (ht : (∑ r ∈ S, (n.choose r:ℝ) * p r) = B) (u : ℕ) :
    ∑ r ∈ S, rankCost n u r B (p r) ≤ normCost n u S B := by
  have w : (0:ℝ) < W n := Nat.cast_pos.mpr (width_pos _)
  unfold normCost
  rw [mul_add]
  apply le_trans _ (add_le_add
    (add_le_add (rank_cauchy hB hp ht (invRoot u)) (rank_cauchy hB hp ht (dOne n u))) le_rfl)
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro r _
  unfold rankCost rankRatio
  field_simp
  ring

theorem bound_by_norm (he : (z,y) ∈ edges n u) (hS : ∀ r ∈ S, r ≤ u)
    (hX : ∀ a, (X a).card ∈ S) (hp : ∀ r ∈ S, avg (lev n r) (counts X) = p r)
    (ht : FarTests u S (counts X) p z y) (hB : 0 < Fintype.card α) :
    correction u (Fintype.card α) (counts X) z y - delta u (Fintype.card α) (counts X) z ≤
      normCost n u S (Fintype.card α) := by
  have h : ∀ r ∈ S, 0 ≤ p r := fun r hr => (hp r hr) ▸ avg_counts_nonneg X (lev n r)
  exact (rank_cost_sum he hS hX hp ht (Nat.cast_nonneg _)).trans
    (rank_cost_norm (Nat.cast_pos.mpr hB) h (rank_mass hX hp) u)

/-- Useful one-norm bound for the nonnegative edge costs. -/
lemma rankNorm_le_sum {f : ℕ → ℝ} (hf : ∀ r ∈ S, 0 ≤ f r) :
    rankNorm n S f ≤ ∑ r ∈ S, √(rankRatio n r) * f r := by
  have h (r) (hr : r ∈ S) : 0 ≤ √(rankRatio n r)*f r := mul_nonneg (sqrt_nonneg _) (hf r hr)
  rw [rankNorm,sqrt_le_iff]
  refine ⟨sum_nonneg h,le_trans ?_ (sum_sq_le_sq_sum_of_nonneg h)⟩
  apply sum_le_sum
  intro r _
  rw [mul_pow,sq_sqrt (rankRatio_nonneg _ _)]

end Furedi.ExactFlow
