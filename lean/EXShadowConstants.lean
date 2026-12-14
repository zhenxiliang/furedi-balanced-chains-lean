import EXRoots

/-!
# Numerical bounds for the regular shadow tests

Each rational comparison uses the square of the requested endpoint
bound. The shift k = u+1-r+i separates a sample radius into one factor
depending on k and another depending on i.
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
variable {C : ℝ} {a : ℕ}

def radiusFactor (n u k : ℕ) : ℝ := √(41*(n:ℝ)/100) * invRoot u k

def pairFactor (v i : ℕ) : ℝ := invRoot v i + invRoot v (i+1)

lemma radiusFactor_nonneg (n u k : ℕ) : 0 ≤ radiusFactor n u k :=
  mul_nonneg (sqrt_nonneg _) (invRoot_nonneg _ _)

lemma pairFactor_nonneg (v i : ℕ) : 0 ≤ pairFactor v i :=
  add_nonneg (invRoot_nonneg _ _) (invRoot_nonneg _ _)

lemma radiusFactor_middle (n : ℕ) (ha : a ≤ k) (hb : k+a ≤ u) :
    radiusFactor n u k ≤ radiusFactor n u a :=
  mul_le_mul_of_nonneg_left (invRoot_middle ha hb) (sqrt_nonneg _)

lemma shadowRad_product (n u v k i : ℕ) :
    shadowRad n (u.choose k * v.choose i) = radiusFactor n u k * invRoot v i := by
  unfold shadowRad radiusFactor invRoot
  rw [Nat.cast_mul,div_mul_eq_div_div,Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity)]
  ring

lemma shadowRad_pair (n u v k i : ℕ) :
    shadowRad n (u.choose k * v.choose i) + shadowRad n (u.choose k * v.choose (i+1)) =
      radiusFactor n u k * pairFactor v i := by
  rw [shadowRad_product,shadowRad_product,pairFactor,mul_add]

private lemma radius_scaled (h : ShadowZone n u) (ha : 2*a+1 ≤ k) (hk : k ≤ 53)
    (hc : 0 ≤ C) (he : (53:ℝ)^(2*a+1) ≤ (43/41*C^2)*(53:ℕ).choose k) :
    (u:ℝ)^a * radiusFactor n u k ≤ C := by
  have e := choose_scaled h.u_min ha hk he
  have m : 41*(n:ℝ)/100 ≤ 41*u/43 := by linarith only [h.n_le]
  unfold radiusFactor
  rw [← mul_assoc]
  apply invRoot_bound (hk.trans h.u_min) (by positivity) hc
  rw [mul_pow,sq_sqrt (by positivity),← pow_mul,Nat.mul_comm a]
  apply (mul_le_mul_of_nonneg_left m (show 0 ≤ (u:ℝ)^(2*a) by positivity)).trans
  rw [pow_succ] at e
  linarith only [e]

private lemma radius_fixed (h : ShadowZone n u) (ha : 1 ≤ k) (hk : k ≤ 53)
    (hc : 0 ≤ C) (he : (53:ℝ) ≤ (43/41*C^2)*(53:ℕ).choose k) :
    radiusFactor n u k ≤ C := by
  simpa using radius_scaled (a:=0) (C:=C) h ha hk hc (by simpa)

private lemma v_fixed (hv : 61 ≤ v) (hk : k ≤ 61) (hc : 0 ≤ C)
    (he : 1 ≤ C^2*((61:ℕ).choose k:ℝ)) : invRoot v k ≤ C := by
  simpa using invRoot_scaled (a:=0) (C:=C) hv (by omega) hk hc (by simpa)

private lemma v_table (hv : 61 ≤ v) :
    invRoot v 1 ≤ 128037/1000000 ∧
    invRoot v 2 ≤ 23377/1000000 ∧
    invRoot v 3 ≤ 5272/1000000 ∧
    invRoot v 4 ≤ 1385/1000000 ∧
    invRoot v 5 ≤ 410/1000000 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    apply v_fixed hv (by norm_num) (by norm_num)
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private lemma v_six (hv : 61 ≤ v) : (v:ℝ) * invRoot v 6 ≤ 8187/1000000 := by
  rw [← pow_one (v:ℝ)]
  apply invRoot_scaled hv (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private lemma u_table (h : ShadowZone n u) :
    radiusFactor n u 2 ≤ 191501/1000000 ∧
    radiusFactor n u 3 ≤ 46446/1000000 ∧
    radiusFactor n u 4 ≤ 13137/1000000 ∧
    radiusFactor n u 5 ≤ 4197/1000000 ∧
    radiusFactor n u 6 ≤ 1484/1000000 ∧
    radiusFactor n u 7 ≤ 573/1000000 ∧
    radiusFactor n u 8 ≤ 239/1000000 ∧
    radiusFactor n u 9 ≤ 107/1000000 ∧
    radiusFactor n u 10 ≤ 51/1000000 ∧
    radiusFactor n u 11 ≤ 26/1000000 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply radius_fixed h (by norm_num) (by norm_num) (by norm_num)
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private lemma u_twelve (h : ShadowZone n u) : (u:ℝ)*radiusFactor n u 12 ≤ 730/1000000 := by
  rw [← pow_one (u:ℝ)]
  apply radius_scaled h (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private lemma u_five (h : ShadowZone n u) : (u:ℝ)*radiusFactor n u 5 ≤ 222411/1000000 := by
  rw [← pow_one (u:ℝ)]
  apply radius_scaled h (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

/-- The full range of i needed on any one regular diagonal. -/
theorem pair_sum (hv : 61 ≤ v) :
    ∑ i ∈ range (v-6), pairFactor v i ≤ 134/100 := by
  have c : (∑ i ∈ range (v-6), invRoot v (i+1)) ≤ 17/100 := by
    rw [← sum_range_add_sum_Ico _ (show 5 ≤ v-6 by omega)]
    have a : ∑ i ∈ Ico 5 (v-6), invRoot v (i+1) ≤ (v:ℝ)*invRoot v 6 := by
      apply sum_middle (invRoot_nonneg _ _) _ (by omega)
      intro i hi
      rw [mem_Ico] at hi
      exact invRoot_middle (by omega) (by omega)
    obtain ⟨t1,t2,t3,t4,t5⟩ := v_table hv
    norm_num [sum_range_succ]
    linarith only [t1,t2,t3,t4,t5,a,v_six hv]
  have d : (∑ i ∈ range (v-6), invRoot v i) ≤ 1 + 17/100 := by
    rw [show v-6 = v-7+1 by omega,sum_range_succ',invRoot_zero,add_comm]
    apply add_le_add_left
    exact le_trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun _ _ _ => invRoot_nonneg _ _)) c
  unfold pairFactor
  rw [sum_add_distrib]
  linarith only [c,d]

namespace ShadowZone

private lemma mid_slice (h : ShadowZone n u) (hb : b ≤ 12) :
    ∑ k ∈ Ico b (u-6), radiusFactor n u k ≤
      (∑ k ∈ Ico b 12, radiusFactor n u k) + (u:ℝ)*radiusFactor n u 12 +
      ∑ k ∈ Ico 7 12, radiusFactor n u k := by
  have := h.u_min
  rw [show u-6 = u+1-7 by omega]
  apply sum_three_parts _ hb (by norm_num) (by norm_num) (by omega) (radiusFactor_nonneg _ _ _)
  · intro k hk
    rw [radiusFactor,radiusFactor,invRoot_symm hk]
  · exact fun _ => radiusFactor_middle n

theorem middle_two (h : ShadowZone n u) :
    (134/100) * (∑ k ∈ Ico 2 (u-6), radiusFactor n u k) ≤ 35/100 := by
  apply (mul_le_mul_of_nonneg_left (h.mid_slice (by norm_num : 2 ≤ 12))
    (show (0:ℝ) ≤ 134/100 by norm_num)).trans
  obtain ⟨t2,t3,t4,t5,t6,t7,t8,t9,t10,t11⟩ := u_table h
  norm_num [sum_Ico_eq_sum_range,sum_range_succ]
  linarith only [t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,u_twelve h]

theorem middle_six (h : ShadowZone n u) :
    (134/100) * (∑ k ∈ Ico 6 (u-6), radiusFactor n u k) ≤ 6/1000 := by
  apply (mul_le_mul_of_nonneg_left (h.mid_slice (by norm_num : 6 ≤ 12))
    (show (0:ℝ) ≤ 134/100 by norm_num)).trans
  obtain ⟨_,_,_,_,t6,t7,t8,t9,t10,t11⟩ := u_table h
  norm_num [sum_Ico_eq_sum_range,sum_range_succ]
  linarith only [t6,t7,t8,t9,t10,t11,u_twelve h]

/-- The regular part of the single adjacent-rank family. -/
theorem adjacent (h : ShadowZone n u) :
    (∑ k ∈ Ico 2 (u-6), radiusFactor n u k * pairFactor (n-(u+1)) (k-1)) ≤
      31/1000 := by
  let v := n-(u+1)
  have hv : 61 ≤ v := h.v_min
  have hu := h.u_min
  have hvu : u+1 ≤ v := h.le_v
  obtain ⟨t2,t3,t4,_⟩ := u_table h
  obtain ⟨c1,c2,c3,c4,c5⟩ := v_table hv
  have rest : ∑ k ∈ Ico 5 (u-6), radiusFactor n u k * pairFactor v (k-1) ≤
      (u:ℝ) * (radiusFactor n u 5 * (invRoot v 4 + invRoot v 5)) := by
    apply sum_middle (mul_nonneg (radiusFactor_nonneg _ _ _)
      (add_nonneg (invRoot_nonneg _ _) (invRoot_nonneg _ _))) _ (by omega)
    intro k hk
    rw [mem_Ico] at hk
    exact mul_le_mul (radiusFactor_middle n (by omega) (by omega))
      (add_le_add (invRoot_middle (by omega) (by omega)) (invRoot_middle (by omega) (by omega)))
      (pairFactor_nonneg _ _) (radiusFactor_nonneg _ _ _)
  rw [← mul_assoc] at rest
  have tail := rest.trans (mul_le_mul (u_five h) (add_le_add c4 c5)
    (add_nonneg (invRoot_nonneg _ _) (invRoot_nonneg _ _)) (by norm_num))
  rw [← sum_Ico_consecutive _ (show 2 ≤ 5 by norm_num) (by omega)]
  apply le_trans (add_le_add (le_refl _) tail)
  norm_num [sum_Ico_eq_sum_range,sum_range_succ,pairFactor]
  have a := mul_le_mul t2 (add_le_add c1 c2)
    (add_nonneg (invRoot_nonneg _ _) (invRoot_nonneg _ _)) (by norm_num)
  have b := mul_le_mul t3 (add_le_add c2 c3)
    (add_nonneg (invRoot_nonneg _ _) (invRoot_nonneg _ _)) (by norm_num)
  have c := mul_le_mul t4 (add_le_add c3 c4)
    (add_nonneg (invRoot_nonneg _ _) (invRoot_nonneg _ _)) (by norm_num)
  dsimp only [v] at a b c
  linarith only [a,b,c]

end ShadowZone

end Furedi.ExactFlow
