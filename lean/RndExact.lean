import RndCompare

/-! Exact simultaneous block colouring from sparse tests in the independent
model. The dependence graph uses whole quota groups as its variables. -/
namespace Furedi.Rnd
open Finset Real TestRounding
open scoped Classical
noncomputable section
variable {I R X J : Type} [Fintype I] [Fintype X] [Fintype R] [Fintype J] {n : ℕ}

theorem local_threshold (hn : 2 ≤ n) :
    exp 1 * (2 * (1/(n:ℝ)^180)) * (((8*n^150 : ℕ) : ℝ)+1) ≤ 1 := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have he : exp 1 ≤ 3 := by
    have a := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := 1) (by simp))).2
    linarith
  have h30 : 54 ≤ (n:ℝ)^30 := by
    refine le_trans ?_ (pow_le_pow_right₀ h1 (by decide : 6 ≤ 30))
    exact (by norm_num : (54:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) h _)
  have h150 := one_le_pow₀ h1 (n := 150)
  push_cast
  calc
    _ ≤ 3 * (2 * (1/(n:ℝ)^180)) * (9 * (n:ℝ)^150) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) _ (by positivity) (by positivity)
      linarith
    _ = 54 * (n:ℝ)^150 / (n:ℝ)^180 := by ring
    _ ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul,show 180 = 30 + 150 by rfl,pow_add]
      exact mul_le_mul_of_nonneg_right h30 (by positivity)

namespace Scheme
attribute [local instance] Split.groupEq
variable (S : Scheme n I R X)

/-- The sets of tests may overlap arbitrarily, provided each vertex is read
by at most n^30 tests and each test reads at most n^20 vertices. -/
theorem exact_paint_small (hn : 2 ≤ n) (A : J → (I → X) → Prop)
    (s : J → Finset I) (v : I → Finset J)
    (ha : ∀ j, Local (s j) (A j)) (hv : ∀ j i, i ∈ s j → j ∈ v i)
    (hs' : ∀ j, (s j).card ≤ n^20) (hv' : ∀ i, (v i).card ≤ n^30)
    (hp : ∀ j, (joint S.paint).prob (A j) ≤ 1/(n:ℝ)^180) :
    ∃ x : I → X, S.Exact x ∧ ∀ j, ¬ A j x := by
  obtain ⟨P⟩ := S.split_exists
  let B := fun j ω => A j (P.draw ω)
  let touch := fun j => (s j).image P.key
  let related := fun g => (layer P.key g).biUnion v
  let N := fun j => (touch j).biUnion related
  have hb (j : J) : Local (touch j) (B j) := by
    intro x y h
    apply ha j
    intro i hi
    exact congrFun (h _ (mem_image_of_mem P.key hi)) i
  have hd (j k : J) (h : k ∉ N j) (_ : k ≠ j) : Disjoint (touch j) (touch k) := by
    apply disjoint_left.mpr
    intro g hj hk
    obtain ⟨i,hi,e⟩ := mem_image.mp hk
    exact h (mem_biUnion.mpr ⟨g,hj,mem_biUnion.mpr ⟨i,(mem_layer _ _ _).mpr e,hv k i hi⟩⟩)
  have hr (g : S.Group) : (related g).card ≤ 8*n^100 * n^30 := by
    refine (card_biUnion_le_card_mul (layer P.key g) v _ (fun i _ => hv' i)).trans ?_
    rw [P.count]
    exact Nat.mul_le_mul_right _ (S.size_upper hn g)
  have hc (j : J) : (N j).card ≤ 8*n^150 := by
    refine (card_biUnion_le_card_mul (touch j) related _ (fun g _ => hr g)).trans ?_
    have h : (touch j).card ≤ n^20 := card_image_le.trans (hs' j)
    exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)
  have hB (j : J) : (joint P.urn).prob (B j) ≤ 2*(1/(n:ℝ)^180) :=
    (P.prob_bound hn (s j) (A j) (ha j) (hs' j)).trans
      (mul_le_mul_of_nonneg_left (hp j) (by norm_num))
  obtain ⟨ω,hw,good⟩ := localLemma P.urn B touch hb N hd (by positivity) hc
    (local_threshold hn) hB
  exact ⟨P.draw ω,P.draw_exact hw,good⟩

theorem exact_paint (hn : 2^320 ≤ n) (A : J → (I → X) → Prop)
    (s : J → Finset I) (v : I → Finset J)
    (ha : ∀ j, Local (s j) (A j)) (hv : ∀ j i, i ∈ s j → j ∈ v i)
    (hs' : ∀ j, (s j).card ≤ n^20) (hv' : ∀ i, (v i).card ≤ n^30)
    (hp : ∀ j, (joint S.paint).prob (A j) ≤ 1/(n:ℝ)^180) :
    ∃ x : I → X, S.Exact x ∧ ∀ j, ¬ A j x :=
  S.exact_paint_small (le_trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 320)) hn)
    A s v ha hv hs' hv' hp

end Scheme
end
end Furedi.Rnd
