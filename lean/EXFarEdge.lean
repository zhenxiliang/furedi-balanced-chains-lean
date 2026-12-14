import EXFarZero
import EXFarNorm

/-!
# Two edge error terms for the long-jump estimate

For k = 5 the distance index i can only be zero. On every other
regular diagonal we sum over all i. The far-end tests use only the
small tail probabilities already proved for them.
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

private def regularBlock (n u : ℕ) :=
  diagTerm u (Ico 5 (u+1-15)) (fun k => if k = 5 then {0} else range (n-(u+1)))

namespace FarZone

private lemma sum_constant (h : FarZone n u) {C : ℝ} (hc : 0 ≤ C) :
    (∑ r ∈ range (u-4+1), ∑ _i ∈ range (min r (n-(u+1))), C) ≤ (n:ℝ)^2*C := by
  have hu := h.lt
  have a (r) (_ : r ∈ range (u-4+1)) :
      ∑ _i ∈ range (min r (n-(u+1))), C ≤ (n:ℝ)*C := by
    rw [sum_const,nsmul_eq_mul,card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_of_right_le (Nat.sub_le _ _)) hc
  apply (sum_le_card_nsmul _ _ _ a).trans
  rw [nsmul_eq_mul,card_range,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : u-4+1 ≤ n)) (by positivity)

private lemma sum_regular (h : FarZone n u) {g : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (hg : ∀ k i, 0 ≤ g k i) (hf : ∀ k, 0 ≤ f k)
    (hgf : ∀ k i, i < n-(u+1) → g k i ≤ f k * pairFactor (n-(u+1)) i) :
    (∑ r ∈ range (u-4+1), ∑ i ∈ range (min r (n-(u+1))), regularBlock n u g r i) ≤
      g 5 0 + (43/10)*(∑ k ∈ Ico 6 (u+1-15), f k) := by
  have hu := h.u_min
  have hs : ∀ r ∈ range (u-4+1), r ≤ u := by
    intro r hr
    rw [mem_range] at hr
    omega
  unfold regularBlock
  apply le_trans (sum_diag hs hg _)
  rw [← sum_Ico_consecutive _ (show 5 ≤ 6 by norm_num) (by omega),
    show Ico 5 6 = ({5} : Finset ℕ) from Nat.Ico_succ_singleton 5,
    sum_singleton,if_pos rfl,sum_singleton,mul_sum]
  apply add_le_add_left
  apply sum_le_sum
  intro k hk
  rw [if_neg (show k ≠ 5 by rw [mem_Ico] at hk;omega)]
  apply le_trans (sum_le_sum (fun i hi => hgf k i (mem_range.mp hi)))
  rw [← mul_sum,mul_comm (43/10)]
  exact mul_le_mul_of_nonneg_left (large_pair_sum h.v_min) (hf k)

private lemma weighted_cost (h : FarZone n u) {g : ℕ → ℕ → ℝ} {f w : ℕ → ℝ} {C : ℝ}
    (hw : ∀ r, 0 ≤ w r ∧ w r ≤ 1) (hg : ∀ k i, 0 ≤ g k i) (hf : ∀ k, 0 ≤ f k)
    (hgf : ∀ k i, i < n-(u+1) → g k i ≤ f k * pairFactor (n-(u+1)) i)
    (hc : 0 ≤ C)
    (hs : ∀ r, r+4 ≤ u → ∀ i < min r (n-(u+1)), u < u+1-r+i+15 →
      w r * tailRatio n u r i * g (u+1-r+i) i ≤ C) :
    (∑ r ∈ range (u-4+1), w r * (∑ i ∈ range (min r (n-(u+1))),
      tailRatio n u r i * g (u+1-r+i) i)) ≤
      g 5 0 + (43/10)*(∑ k ∈ Ico 6 (u+1-15), f k) + (n:ℝ)^2*C := by
  have hu := h.u_min
  apply le_trans _ (add_le_add (h.sum_regular hg hf hgf) (h.sum_constant hc))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  rw [mem_range] at hr
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  rw [← mul_assoc]
  by_cases full : u < u+1-r+i+15
  · apply le_trans (hs r (by omega) i hi full)
    exact le_add_of_nonneg_left (diagTerm_nonneg hg _ _ _)
  apply le_trans _ (le_add_of_nonneg_right hc)
  have e : u+1-r+i ∈ Ico 5 (u+1-15) ∧
      i ∈ (if u+1-r+i = 5 then ({0} : Finset ℕ) else range (n-(u+1))) := by
    rw [mem_Ico]
    split <;> simp only [mem_range,mem_singleton] <;> omega
  rw [regularBlock,diagTerm,if_pos e]
  apply mul_le_of_le_one_left (hg _ _)
  exact (mul_le_of_le_one_right (hw r).1 (tailRatio_le_one h.lt (by omega) i)).trans (hw r).2

private lemma small_root_tail (h : FarZone n u) (hr : r ≤ u) (hk : u < u+1-r+i+15) :
    √(rankRatio n r) * tailRatio n u r i ≤ 1/(n:ℝ)^20 := by
  have a := tailRatio_nonneg n u r i
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (rankRatio_nonneg _ _),div_pow,one_pow,← pow_mul]
  have e := mul_le_of_le_one_right a (tailRatio_le_one h.lt hr i)
  rw [sq]
  exact (mul_le_mul_of_nonneg_left e (rankRatio_nonneg _ _)).trans (h.small_tail hr hk)

theorem one_norm (h : FarZone n u) :
    rankNorm n (range (u-4+1)) (dOne n u) ≤ (13/100)*invRoot u 4 := by
  let v := n-(u+1)
  have a (r) (hr : r+4 ≤ u) (i) (hi : i < min r v) (hk : u < u+1-r+i+15) :
      √(rankRatio n r) * tailRatio n u r i *
        (invRoot u (u+1-r+i) * pairFactor v i) ≤ 2/(n:ℝ)^20 := by
    have b : pairFactor v i ≤ 2 := by
      rw [pairFactor]
      linarith only [invRoot_le_one (n:=v) (k:=i) (by omega),
        invRoot_le_one (n:=v) (k:=i+1) (by omega)]
    have c : invRoot u (u+1-r+i) * pairFactor v i ≤ 2 :=
      (mul_le_of_le_one_left (pairFactor_nonneg _ _) (invRoot_le_one (by omega))).trans b
    exact (mul_le_mul (h.small_root_tail (by omega : r ≤ u) hk) c
      (mul_nonneg (invRoot_nonneg _ _) (pairFactor_nonneg _ _)) (by positivity)).trans_eq (by ring)
  apply (rankNorm_le_sum (fun _ _ => dOne_nonneg n u _)).trans
  unfold dOne
  apply le_trans (h.weighted_cost (w:=fun r => √(rankRatio n r))
    (g:=fun k i => invRoot u k * pairFactor v i) (f:=invRoot u)
    (fun r => ⟨sqrt_nonneg _,sqrt_le_one.mpr (rankRatio_le_one _ _)⟩)
    (fun _ _ => mul_nonneg (invRoot_nonneg _ _) (pairFactor_nonneg _ _))
    (invRoot_nonneg _) (fun _ _ _ => le_rfl) (by positivity : 0 ≤ 2/(n:ℝ)^20) a)
  apply (add_le_add (one_central h.u_min h.v_min) h.spare_one).trans_eq
  ring

theorem two_sum (h : FarZone n u) :
    (∑ r ∈ range (u-4+1), rankRatio n r * dTwo n u r) ≤ 2*invRoot u 5 ^ 2 := by
  let v := n-(u+1)
  have a (r) (hr : r+4 ≤ u) (i) (hi : i < min r v) (hk : u < u+1-r+i+15) :
      rankRatio n r * tailRatio n u r i *
        (invRoot u (u+1-r+i) * invRoot v i)^2 ≤ 1/(n:ℝ)^40 := by
    apply le_trans _ (h.small_tail (by omega : r ≤ u) hk)
    apply mul_le_of_le_one_right (mul_nonneg (rankRatio_nonneg _ _) (tailRatio_nonneg _ _ _ _))
    have b : invRoot u (u+1-r+i) * invRoot v i ≤ 1 :=
      (mul_le_of_le_one_left (invRoot_nonneg _ _) (invRoot_le_one (by omega))).trans
        (invRoot_le_one (by omega))
    exact (pow_le_pow_left₀ (mul_nonneg (invRoot_nonneg _ _) (invRoot_nonneg _ _)) b 2).trans_eq
      (by norm_num)
  have b (k i : ℕ) (hi : i < v) : (invRoot u k * invRoot v i)^2 ≤
      invRoot u k ^ 2 * pairFactor v i := by
    rw [mul_pow,pairFactor]
    exact mul_le_mul_of_nonneg_left
      ((invRoot_sq_le hi.le).trans (le_add_of_nonneg_right (invRoot_nonneg _ _))) (sq_nonneg _)
  unfold dTwo
  apply le_trans (h.weighted_cost (w:=rankRatio n)
    (g:=fun k i => (invRoot u k * invRoot v i)^2) (f:=fun k => invRoot u k ^ 2)
    (fun r => ⟨rankRatio_nonneg _ _,rankRatio_le_one _ _⟩)
    (fun _ _ => sq_nonneg _) (fun _ => sq_nonneg _) b (by positivity : 0 ≤ 1/(n:ℝ)^40) a)
  dsimp only
  rw [invRoot_zero,mul_one]
  apply (add_le_add (two_central h.u_min) h.spare_two).trans_eq
  ring

end FarZone

end Furedi.ExactFlow
