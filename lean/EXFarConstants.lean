import EXFarDefs

/-! Endpoint estimates for the three coefficient sequences in the far test. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d a l : ℕ} {C : ℝ}

lemma invRoot_sq_relative (hd : d ≤ n) (ha : l+a ≤ k) (hk : k ≤ d)
    (he : (d:ℝ)^a * d.choose l ≤ C * d.choose k) :
    (n:ℝ)^a * invRoot n k ^ 2 ≤ C * invRoot n l ^ 2 := by
  have p : (0:ℝ) < n.choose l := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have q : (0:ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [invRoot_sq,invRoot_sq,← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,
      div_le_div_iff₀ q p]
  exact choose_scaled_bound hd ha hk he

lemma invRoot_sq_le (h : k ≤ n) : invRoot n k ^ 2 ≤ invRoot n k := by
  rw [sq]
  exact mul_le_of_le_one_right (invRoot_nonneg _ _) (invRoot_le_one h)

lemma large_invRoot_one (hv : 1320 ≤ v) : invRoot v 1 ≤ 28/1000 := by
  have a : (v:ℝ)^0*invRoot v 1 ≤ 28/1000 := by
    apply invRoot_scaled hv (by norm_num) (by norm_num) (by norm_num)
    norm_num
  simpa using a

private lemma second (hv : 1320 ≤ v) : invRoot v 2 ≤ 11/10000 := by
  have a : (v:ℝ)^0*invRoot v 2 ≤ 11/10000 := by
    apply invRoot_scaled hv (by norm_num) (by norm_num) (by norm_num)
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  simpa using a

private lemma third (hv : 1320 ≤ v) : (v:ℝ)*invRoot v 3 ≤ 68/1000 := by
  rw [← pow_one (v:ℝ)]
  apply invRoot_scaled hv (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

lemma large_pair_zero (hv : 1320 ≤ v) : pairFactor v 0 ≤ 103/100 := by
  rw [pairFactor,invRoot_zero]
  linarith only [large_invRoot_one hv]

lemma large_pair_sum (hv : 1320 ≤ v) :
    ∑ i ∈ range v, pairFactor v i ≤ 43/10 := by
  have e := sum_three_parts (invRoot v) (b:=0) (a:=0) (l:=3) (by norm_num) (by norm_num)
    (by norm_num) (by omega) (invRoot_nonneg _ _)
    (fun _ hk => invRoot_symm hk) (fun _ => invRoot_middle)
  rw [Nat.Ico_zero_eq_range,Nat.sub_zero] at e
  have h : ∑ i ∈ range (v+1), invRoot v i ≤ 215/100 := by
    apply e.trans
    norm_num [sum_range_succ]
    linarith only [large_invRoot_one hv,second hv,third hv]
  have a : ∑ i ∈ range v, invRoot v i ≤ 215/100 := by
    rw [sum_range_succ] at h
    exact (le_add_of_nonneg_right (invRoot_nonneg v v)).trans h
  have b : ∑ i ∈ range v, invRoot v (i+1) ≤ 215/100 := by
    rw [sum_range_succ'] at h
    exact (le_add_of_nonneg_right (invRoot_nonneg v 0)).trans h
  rw [show pairFactor v = (fun i => invRoot v i + invRoot v (i+1)) by rfl,
    sum_add_distrib]
  linarith only [a,b]

private lemma first_relative (hu : 1320 ≤ u) (hl : 4 ≤ k) (hk : k ≤ 1320)
    (hc : 0 ≤ C) (he : ((1320:ℕ).choose 4:ℝ) ≤ C^2 * (1320:ℕ).choose k) :
    invRoot u k ≤ C*invRoot u 4 := by
  simpa using invRoot_relative (l:=4) (a:=0) (C:=C) hu hl hk hc (by simpa)

private lemma first_table (hu : 1320 ≤ u) :
    invRoot u 5 ≤ (62/1000)*invRoot u 4 ∧
    invRoot u 6 ≤ (42/10000)*invRoot u 4 ∧
    invRoot u 7 ≤ (31/100000)*invRoot u 4 ∧
    invRoot u 8 ≤ (24/1000000)*invRoot u 4 ∧
    invRoot u 9 ≤ (2/1000000)*invRoot u 4 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    apply first_relative hu (by norm_num) (by norm_num) (by norm_num)
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private lemma first_ten (hu : 1320 ≤ u) :
    (u:ℝ)*invRoot u 10 ≤ (23/100000)*invRoot u 4 := by
  rw [← pow_one (u:ℝ)]
  apply invRoot_relative hu (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

private lemma square_relative (hu : 1320 ≤ u) (hl : l ≤ k) (hk : k ≤ 1320)
    (he : ((1320:ℕ).choose l:ℝ) ≤ C * (1320:ℕ).choose k) :
    invRoot u k ^ 2 ≤ C*invRoot u l ^ 2 := by
  simpa using invRoot_sq_relative (l:=l) (a:=0) (C:=C) hu hl hk (by simpa)

lemma zero_central (hu : 1320 ≤ u) :
    invRoot u 4 ^ 2 + invRoot u 5 ^ 2 + (u:ℝ)*invRoot u 6 ^ 2 ≤
      (1027/1000)*invRoot u 4 ^ 2 := by
  have a : invRoot u 5 ^ 2 ≤ (38/10000)*invRoot u 4 ^ 2 := by
    apply square_relative hu (by norm_num) (by norm_num)
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  have b : (u:ℝ)*invRoot u 6 ^ 2 ≤ (229/10000)*invRoot u 4 ^ 2 := by
    rw [← pow_one (u:ℝ)]
    apply invRoot_sq_relative hu (by norm_num) (by norm_num)
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  linarith only [a,b,sq_nonneg (invRoot u 4)]

private lemma central_sum {f : ℕ → ℝ} (hu : 1320 ≤ u) (hp : 0 ≤ f 10)
    (hg : ∀ k, 10 ≤ k → k+10 ≤ u → f k ≤ f 10) :
    ∑ k ∈ Ico 6 (u+1-15), f k ≤
      (∑ k ∈ Ico 6 10, f k) + (u:ℝ)*f 10 := by
  rw [← sum_Ico_consecutive _ (by norm_num : 6 ≤ 10) (by omega)]
  apply add_le_add_left
  apply sum_middle hp _ (by omega)
  intro k hk
  rw [mem_Ico] at hk
  exact hg k hk.1 (by omega)

lemma one_central (hu : 1320 ≤ u) (hv : 1320 ≤ v) :
    invRoot u 5 * pairFactor v 0 + (43/10)*(∑ k ∈ Ico 6 (u+1-15), invRoot u k) ≤
      (10/100)*invRoot u 4 := by
  have b := central_sum (f:=invRoot u) hu (invRoot_nonneg _ _) (fun _ => invRoot_middle)
  have a := mul_le_mul_of_nonneg_left (large_pair_zero hv) (invRoot_nonneg u 5)
  obtain ⟨t5,t6,t7,t8,t9⟩ := first_table hu
  norm_num [sum_Ico_eq_sum_range,sum_range_succ] at b ⊢
  linarith only [a,b,t5,t6,t7,t8,t9,first_ten hu,invRoot_nonneg u 4]

lemma two_central (hu : 1320 ≤ u) :
    invRoot u 5 ^ 2 + (43/10)*(∑ k ∈ Ico 6 (u+1-15), invRoot u k ^ 2) ≤
      (11/10)*invRoot u 5 ^ 2 := by
  have b := central_sum (f:=fun k => invRoot u k ^ 2) hu (sq_nonneg _)
    (fun _ hk hk' => pow_le_pow_left₀ (invRoot_nonneg _ _) (invRoot_middle hk hk') 2)
  have c : invRoot u 6 ^ 2 ≤ (5/1000)*invRoot u 5 ^ 2 := by
    apply square_relative hu (by norm_num) (by norm_num)
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  have d : (u:ℝ)*invRoot u 10 ^ 2 ≤ (1/10000)*invRoot u 5 ^ 2 := by
    rw [← pow_one (u:ℝ)]
    apply invRoot_sq_relative hu (by norm_num) (by norm_num)
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  have e : ∑ k ∈ Ico 6 10, invRoot u k ^ 2 ≤ (4:ℝ)*invRoot u 6 ^ 2 := by
    apply sum_middle (n:=4) (sq_nonneg _) _ (by norm_num)
    intro k hk
    rw [mem_Ico] at hk
    exact pow_le_pow_left₀ (invRoot_nonneg _ _) (invRoot_middle hk.1 (by omega)) _
  dsimp only at b
  linarith only [b,c,d,e,sq_nonneg (invRoot u 5)]

end Furedi.ExactFlow
