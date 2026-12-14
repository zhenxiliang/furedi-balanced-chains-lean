import EXFarDefs

/-! From the three Bernstein tests to the cost of each active rank. -/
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

lemma farRad_binomial (n u k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    farRad n p (u.choose k) = √(dose n*p) * invRoot u k := by
  have e : 2*p*(85*(n:ℝ)/100) = dose n * p := by unfold dose;ring
  rw [farRad,e,Real.sqrt_div (mul_nonneg (dose_nonneg _) hp),invRoot]
  ring

lemma farRad_product (n u v k i : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    farRad n p (u.choose k * v.choose i) =
      √(dose n*p) * (invRoot u k * invRoot v i) := by
  have e : 2*p*(85*(n:ℝ)/100) = dose n * p := by unfold dose;ring
  rw [farRad,e,Real.sqrt_div (mul_nonneg (dose_nonneg _) hp),
    Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg (u.choose k)),invRoot,invRoot]
  ring

lemma farBias_product (n u v k i : ℕ) :
    farBias n (u.choose k * v.choose i) =
      dose n/3 * (invRoot u k * invRoot v i)^2 := by
  rw [farBias,mul_pow,invRoot_sq,invRoot_sq,Nat.cast_mul,dose]
  ring

private lemma pair_estimate (he : (z,y) ∈ edges n u)
    (ht : FarTests u S m p z y) (hr : r ∈ S) (hru : r ≤ u) (hp : 0 ≤ p r)
    (hi : i < min r (n-(u+1))) :
    avg (testA r i z y) m - avg (testB r i z y) m ≤
      √(dose n * p r) * (invRoot u (u+1-r+i) * pairFactor (n-(u+1)) i) +
      dose n/3 * (invRoot u (u+1-r+i) * invRoot (n-(u+1)) i)^2 := by
  have t := ht.pair r hr i hi
  rw [testA_card he hi hru,testB_card he hi hru,farRad_product _ _ _ _ _ hp,
    farRad_product _ _ _ _ _ hp,farBias_product] at t
  unfold pairFactor
  linarith only [t.1,t.2]

private lemma edge_cost (he : (z,y) ∈ edges n u)
    (ht : FarTests u S m p z y) (hr : r ∈ S) (hru : r ≤ u) (hp : 0 ≤ p r)
    (hB : 0 ≤ B) :
    (∑ i ∈ range (min r (n-(u+1))), (tail n u r i:ℝ) / B *
      (avg (testA r i z y) m - avg (testB r i z y) m)) ≤
      (n.choose r:ℝ) / B * (√(dose n * p r) * dOne n u r + dose n / 3 * dTwo n u r) := by
  have hz : z.card = u := (in_edges.mp he).1
  have nr : (0:ℝ) < n.choose r :=
    Nat.cast_pos.mpr (Nat.choose_pos (hru.trans (hz ▸ cube_card_le z)))
  unfold dOne dTwo
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i hi
  apply (mul_le_mul_of_nonneg_left (pair_estimate he ht hr hru hp (mem_range.mp hi))
      (show 0 ≤ (tail n u r i:ℝ) / B by positivity)).trans_eq
  unfold tailRatio
  by_cases hb : B = 0
  · simp [hb]
  field_simp
  ring

private lemma test_rank (he : (z,y) ∈ edges n u)
    (ht : FarTests u S m p z y) (hr : r ∈ S) (hru : r ≤ u) (hp : 0 ≤ p r)
    (hc : avg (lev n r) m = p r) (hB : 0 ≤ B) :
    (∑ i ∈ range (min r (n-(u+1))), (tail n u r i:ℝ) / B *
      (avg (testA r i z y) m - avg (testB r i z y) m)) -
      (n.choose r:ℝ) / B * (avg (z.powersetCard r) m - avg (lev n r) m) ≤
      rankCost n u r B (p r) := by
  have hz : z.card = u := (in_edges.mp he).1
  have v := ht.vertex r hr
  rw [card_powersetCard,hz,farRad_binomial _ _ _ hp] at v
  rw [hc,rankCost]
  have t := mul_le_mul_of_nonneg_left v (show 0 ≤ (n.choose r:ℝ)/B by positivity)
  linarith only [t,edge_cost he ht hr hru hp hB]

/-- Arbitrary active ranks. Ranks outside S contribute exactly zero. -/
theorem rank_cost_sum (he : (z,y) ∈ edges n u) (hS : ∀ r ∈ S, r ≤ u)
    (hX : ∀ a, (X a).card ∈ S) (hp : ∀ r ∈ S, avg (lev n r) (counts X) = p r)
    (ht : FarTests u S (counts X) p z y) (hB : 0 ≤ B) :
    correction u B (counts X) z y - delta u B (counts X) z ≤
      ∑ r ∈ S, rankCost n u r B (p r) := by
  have sub : S ⊆ range (u+1) := fun r hr => mem_range.mpr (Nat.lt_succ_of_le (hS r hr))
  unfold correction delta
  rw [← sum_sub_distrib]
  apply le_trans (le_of_eq (sum_subset sub ?_).symm)
  · apply sum_le_sum
    intro r hr
    exact test_rank he ht hr (hS _ hr) ((hp r hr) ▸ avg_counts_nonneg X (lev n r)) (hp _ hr) hB
  intro r _ hr
  have zero := absent_rank hX hr
  have hz : z.powersetCard r ⊆ lev n r :=
    fun _ hx => in_lev.mpr (mem_powersetCard.mp hx).2
  rw [avg_zero hz zero,avg_zero (Subset.refl (lev n r)) zero,sub_self,mul_zero,sub_zero]
  apply sum_eq_zero
  intro i _
  rw [avg_zero (testA_subset _ _ _ _) zero,avg_zero (testB_subset _ _ _ _) zero,
    sub_self,mul_zero]

lemma singleton_cost (hu : u < n) (hr : r ≤ u) (hB : 0 < B) :
    rankCost n u r B (B / n.choose r) = sideCost n u r B := by
  have hn : (0:ℝ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos (hr.trans hu.le))
  have ha := dose_nonneg n
  have e : (n.choose r:ℝ) / B * √(dose n * (B / n.choose r)) =
      √(dose n * n.choose r / B) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    ring
  rw [rankCost,sideCost,mul_add,← mul_assoc,e]
  ring

theorem oneSide_single (hu : u < n) (hr : r ≤ u) (hX : ∀ a, (X a).card = r)
    (hB : 0 < Fintype.card α) (hp : avg (lev n r) (counts X) = p r)
    (ht : ∀ e ∈ edges n u, FarTests u {r} (counts X) p e.1 e.2) :
    OneSide u (Fintype.card α) (counts X) (sideCost n u r (Fintype.card α)) := by
  have q : p r = (Fintype.card α:ℝ) / n.choose r := by
    rw [← hp,avg_counts_rank]
    simp [hX]
  rintro ⟨z,y⟩ he
  have a := rank_cost_sum he (S:={r}) (by simpa) (X:=X) (by simpa)
    (by simpa using hp) (ht _ he) (Nat.cast_nonneg (α:=ℝ) (Fintype.card α))
  rw [sum_singleton,q,singleton_cost hu hr (Nat.cast_pos.mpr hB)] at a
  exact a

end Furedi.ExactFlow
