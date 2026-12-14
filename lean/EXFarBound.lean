import EXFarEdge

/-!
# Explicit far-jump theorem

The dimension threshold is 3000 and both intermediate ranks, viewed
from their respective endpoints, are at least 44 percent of n.
All comparisons use the actual endpoint mass, not a typical rank density.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {α β : Type*} [Fintype α] [Fintype β] {X : α → Cube n} {Y : β → Cube n}

lemma size_pos {B : ℕ} (hB : 2*W n ≤ B*n^2) : 0 < B := by
  by_contra! h
  have e : B = 0 := by omega
  rw [e,zero_mul] at hB
  have := width_pos n
  omega

namespace FarZone

private lemma cubic (h : FarZone n u) {C : ℝ} (h3 : 3 ≤ k) (hk : k ≤ 1320)
    (he : (3000:ℝ)^3 ≤ C * (1320:ℕ).choose k) :
    (n:ℝ)^3 ≤ C * u.choose k := by
  have a : (1320:ℝ)^3 ≤ ((44/100)^3*C) * (1320:ℕ).choose k := by linarith only [he]
  have e := choose_scaled h.u_min h3 hk a
  have g : 44*(n:ℝ) ≤ 100*u := by exact_mod_cast h.low
  linarith only [e,pow_le_pow_left₀ (by positivity) g 3]

private lemma first_final (h : FarZone n u) :
    √(85/100*(n:ℝ)^3) * invRoot u 4 ≤ 427/1000 := by
  have p := h.u_min
  have a := h.cubic (k:=4) (C:=(427/1000)^2/(85/100)) (by norm_num) (by norm_num) (by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial])
  apply invRoot_bound (by omega) (by positivity) (by norm_num)
  rw [sq_sqrt (by positivity)]
  linarith only [a]

private lemma second_final (h : FarZone n u) :
    (85/100*(n:ℝ)^3/3) * (2*invRoot u 5 ^ 2) ≤ 5/10000 := by
  have p : (0:ℝ) < u.choose 5 :=
    Nat.cast_pos.mpr (Nat.choose_pos (by have := h.u_min;omega))
  have a := h.cubic (k:=5) (C:=(5/10000)*3/(2*(85/100))) (by norm_num) (by norm_num) (by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial])
  rw [invRoot_sq,← mul_div_assoc,mul_one,← mul_div_assoc,div_le_iff₀ p]
  linarith only [a]

private lemma dose_small {B : ℕ} (hB : 2*W n ≤ B*n^2) :
    dose n * W n / B ≤ 85/100*(n:ℝ)^3 := by
  have e : (2:ℝ) * W n ≤ B * (n:ℝ)^2 := by exact_mod_cast hB
  rw [dose,div_le_iff₀ (Nat.cast_pos.mpr (size_pos hB))]
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n)]

theorem normCost_bound (h : FarZone n u) {B : ℕ} (hB : 2*W n ≤ B*n^2) :
    normCost n u (range (u-4+1)) B ≤ 492/1000 := by
  have d := dose_small hB
  have a := mul_le_mul (sqrt_le_sqrt d) (add_le_add h.zero_norm h.one_norm)
    (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sqrt_nonneg _)
  have b := mul_le_mul (div_le_div_of_nonneg_right d (show (0:ℝ) ≤ 3 by norm_num))
    h.two_sum (sum_nonneg (fun _ _ => mul_nonneg (rankRatio_nonneg _ _) (dTwo_nonneg _ _ _)))
    (by positivity)
  rw [div_div,mul_comm (B:ℝ) 3] at b
  unfold normCost
  linarith only [a,b,h.first_final,h.second_final]

end FarZone

theorem far9_bound (h : FarZone n u) (he : (z,y) ∈ edges n u)
    (hX : ∀ a, (X a).card+4 ≤ u) (hB : 2*W n ≤ Fintype.card α*n^2)
    (hp : ∀ r ∈ range (u-4+1), avg (lev n r) (counts X) = p r)
    (ht : FarTests u (range (u-4+1)) (counts X) p z y) :
    correction u (Fintype.card α) (counts X) z y - delta u (Fintype.card α) (counts X) z ≤
      492/1000 := by
  apply le_trans _ (h.normCost_bound hB)
  apply bound_by_norm he _ _ hp ht (size_pos hB)
  · intro r hr
    rw [mem_range] at hr
    omega
  · intro a
    rw [mem_range]
    have := hX a
    omega

theorem far9_side (h : FarZone n u) (hX : ∀ a, (X a).card+4 ≤ u)
    (hB : 2*W n ≤ Fintype.card α*n^2)
    (hp : ∀ r ∈ range (u-4+1), avg (lev n r) (counts X) = p r)
    (ht : ∀ e ∈ edges n u, FarTests u (range (u-4+1)) (counts X) p e.1 e.2) :
    OneSide u (Fintype.card α) (counts X) (1/2) := by
  rintro ⟨z,y⟩ he
  exact (far9_bound h he hX hB hp (ht _ he)).trans (by norm_num)

theorem far9_perfect (h : FarZone n u) (hX : ∀ a, (X a).card+4 ≤ u)
    (hY : ∀ b, u+5 ≤ (Y b).card) (hc : Fintype.card α = Fintype.card β)
    (hB : 2*W n ≤ Fintype.card α*n^2)
    (px : ∀ r ∈ range (u-4+1), avg (lev n r) (counts X) = p₁ r)
    (py : ∀ r ∈ range (n-(u+1)-4+1), avg (lev n r) (counts fun b => (Y b)ᶜ) = p₂ r)
    (tx : ∀ e ∈ edges n u, FarTests u (range (u-4+1)) (counts X) p₁ e.1 e.2)
    (ty : ∀ e ∈ edges n (n-(u+1)), FarTests (n-(u+1)) (range (n-(u+1)-4+1))
      (counts fun b => (Y b)ᶜ) p₂ e.1 e.2) :
    ∃ f : α ≃ β, ∀ a, X a ⊆ Y (f a) := by
  have hY' (b) : (Y b)ᶜ.card + 4 ≤ n-(u+1) := by
    rw [cube_compl_card]
    have := hY b
    have := cube_card_le (Y b)
    omega
  exact far_perfect_half h.lt (fun a => by have := hX a;omega)
    (fun b => by have := hY b;omega) hc (far9_side h hX hB px tx)
    (far9_side h.dual (X:=fun b => (Y b)ᶜ) hY' (hc ▸ hB) py ty)

end Furedi.ExactFlow
