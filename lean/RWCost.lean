import RWCostSum
import OXInput

/-!
# A direct integer test for the single-rank jumps

The source and target ranks are fixed throughout one group. The
estimates also apply below dimension 3000, with the larger mass and
the extra endpoint conditions encoded by SingleZone.
-/
namespace Furedi.ExactFlow.SingleZone
open Finset Real Outer
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {n u r t B : ℕ} {w : ℝ}
    {R K : Type} {b : R → ℕ} {q : ℕ}

lemma one_le (H : SingleZone n u r) (hw : 0 ≤ w) :
    w * dOne n u r ≤ majorant n u r w := by
  have hd := H.dual
  have hg := H.gap
  rw [dOne,mul_sum,majorant]
  apply sum_le_sum
  intro i _
  have e := tailRatio_le_one (show u < n by omega) (show r ≤ u by omega) i
  unfold term
  rw [mul_assoc w (invRoot u _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (mul_nonneg (invRoot_nonneg _ _) (pairFactor_nonneg _ _)) e) hw

lemma two_le (H : SingleZone n u r) (hw : 0 ≤ w) :
    w^2 * dTwo n u r ≤ majorant n u r w ^ 2 := by
  have hd := H.dual
  have hg := H.gap
  rw [dTwo,mul_sum,majorant]
  refine le_trans ?_ (sum_sq_le_sq_sum_of_nonneg
    (fun i _ => term_nonneg n u r hw i))
  apply sum_le_sum
  intro i _
  have e := tailRatio_le_one (show u < n by omega) (show r ≤ u by omega) i
  unfold term
  rw [mul_assoc w (invRoot u _),mul_pow w]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  apply (mul_le_of_le_one_left (sq_nonneg _) e).trans
  apply pow_le_pow_left₀ (mul_nonneg (invRoot_nonneg _ _) (invRoot_nonneg _ _))
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (invRoot_nonneg _ _)) (invRoot_nonneg _ _)

lemma cost_bound (H : SingleZone n u r) (hB : 64*W n ≤ B*n^2) :
    sideCost n u r B ≤ 167/400 := by
  have hp := load_nonneg n r B
  have hs := load_bound r hB
  have h₀ := H.first hp hs
  have h₁ := (H.one_le hp).trans (H.bound hp hs)
  have h₂ := (H.two_le hp).trans
    (pow_le_pow_left₀ (majorant_nonneg n u r hp) (H.bound hp hs) 2)
  have eq : sideCost n u r B =
      load n r B * (invRoot u r + dOne n u r) + (load n r B ^ 2 * dTwo n u r)/3 := by
    rw [sideCost,load_sq,load]
    ring
  rw [eq]
  linarith only [h₀,h₁,h₂]

theorem side (H : SingleZone n u r) (hB : 64*W n ≤ B*n^2) :
    sideCost n u r B ≤ 1/2 :=
  (H.cost_bound hB).trans (by norm_num)

/-- Integer checks suffice for the second branch of Jump. -/
theorem jump [Fintype K] (hn : 279 ≤ n) (H : SingleZone n u r)
    (H' : SingleZone n (n-(u+1)) (n-t))
    (hB : 64*W n ≤ Fintype.card K*n^2)
    (lo hi : K ↪ Site b q) (hl : ∀ i, (lo i).rank = r) (hh : ∀ i, (hi i).rank = t) :
    Jump n lo hi := by
  have h₀ := H.dual
  have h₁ := H.gap
  have h₂ := H'.gap
  refine ⟨hn,u,by omega,Or.inr ⟨r,t,by omega,by omega,hl,hh,mass_pos hB,?_⟩⟩
  exact (add_le_add (H.side hB) (H'.side hB)).trans_eq (by norm_num)

end
end Furedi.ExactFlow.SingleZone
