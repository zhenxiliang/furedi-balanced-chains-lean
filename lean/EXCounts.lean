import EXMarginals

/-! Convert between labels with multiplicities, rank averages, and the
uniform extension of each label to the target rank. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
set_option maxHeartbeats 800000

variable {j : ℕ} {α : Type*} [Fintype α] {X : α → Cube n}

lemma counts_nonneg (X : α → Cube n) (x : Cube n) : 0 ≤ counts X x :=
  Nat.cast_nonneg _

lemma sum_counts_on (X : α → Cube n) (S : Finset (Cube n)) :
    (∑ x ∈ S, counts X x) = ((univ.filter fun a => X a ∈ S).card:ℝ) := by
  unfold counts
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]

lemma sum_counts_rank (X : α → Cube n) (r : ℕ) :
    (∑ x ∈ lev n r, counts X x) = ((univ.filter fun a => (X a).card = r).card:ℝ) := by
  simp [sum_counts_on]

lemma avg_counts_rank (X : α → Cube n) (r : ℕ) :
    avg (lev n r) (counts X) = ((univ.filter fun a => (X a).card = r).card:ℝ) /
      n.choose r := by
  rw [avg,sum_counts_rank,lev_card]

lemma sum_counts (hX : ∀ a, (X a).card ≤ u) (f : Cube n → ℝ) :
    (∑ r ∈ range (u+1), ∑ x ∈ lev n r, counts X x * f x) = ∑ a, f (X a) := by
  let S := univ.filter fun x : Cube n => x.card ≤ u
  have hS (a) (_ : a ∈ (univ : Finset α)) : X a ∈ S :=
    mem_filter.mpr ⟨mem_univ _,hX a⟩
  have hT (x) (hx : x ∈ S) : x.card ∈ range (u+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
  rw [← sum_fiberwise_of_maps_to' (g:=X) hS f]
  simp only [sum_const,nsmul_eq_mul]
  rw [← sum_fiberwise_of_maps_to (g:=Finset.card) hT]
  apply sum_congr rfl
  intro r hr
  have e : S.filter (fun x => x.card = r) = lev n r := by
    ext x
    simp only [S,mem_filter,mem_univ,true_and,in_lev]
    rw [mem_range] at hr
    omega
  rw [e]
  rfl

lemma sum_counts_total (hX : ∀ a, (X a).card ≤ u) :
    (∑ r ∈ range (u+1), ∑ x ∈ lev n r, counts X x) = Fintype.card α := by
  simpa using sum_counts hX (fun _ => 1)

lemma step_sum_lev (hx : x.card ≤ j) (hj : j ≤ n) :
    ∑ y ∈ lev n j, Route.step x j y = 1 := by
  rw [← Route.step_total x hx hj]
  apply sum_subset (subset_univ _)
  intro y _ hy
  simp [Route.step,show y.card ≠ j from mt in_lev.mpr hy]

lemma step_support (h : Route.step x j y ≠ 0) : x ⊆ y ∧ y.card = j := by
  by_contra e
  simp [Route.step,e] at h

lemma cube_card_le (x : Cube n) : x.card ≤ n := by simpa using card_le_univ x

lemma rank_extension (hy : y.card = j) (hr : r ≤ j) (m : Cube n → ℝ) :
    (n.choose j:ℝ) * (∑ x ∈ lev n r, m x * Route.step x j y) =
      n.choose r * avg (y.powersetCard r) m := by
  have hj : j ≤ n := hy ▸ cube_card_le y
  have red (x) (hx : x ∈ lev n r) : m x * Route.step x j y =
      if x ⊆ y then m x / Route.den n r j else 0 := by
    simp [Route.step,hy,in_lev.mp hx,mul_ite,div_eq_mul_inv]
  have e : (lev n r).filter (fun x => x ⊆ y) = y.powersetCard r := by
    ext x
    simp [mem_powersetCard,and_comm]
  rw [sum_congr rfl red,← sum_filter,e,← sum_div,avg,card_powersetCard,hy,Route.den]
  have p : (0:ℝ) < (n-r).choose (j-r) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have q : (0:ℝ) < j.choose r := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have b : (n.choose j:ℝ) * j.choose r = n.choose r * ((n-r).choose (j-r):ℝ) := by
    exact_mod_cast Nat.choose_mul hj hr
  field_simp
  linear_combination (∑ x ∈ y.powersetCard r, m x) * b

/-- The prefix u is fixed. This identity applies to either intermediate
rank even when labels repeat, and also when the family is empty. -/
theorem delta_step (hX : ∀ a, (X a).card ≤ u) (hu : u ≤ j) (hy : y.card = j) (B : ℝ) :
    delta u B (counts X) y =
      ((n.choose j:ℝ) * (∑ a, Route.step (X a) j y) - Fintype.card α) / B := by
  unfold delta
  rw [← sum_counts hX (fun x => Route.step x j y),← sum_counts_total hX,mul_sum,
    ← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro r hr
  have le : r ≤ j := (Nat.le_of_lt_succ (mem_range.mp hr)).trans hu
  rw [rank_extension hy le,← card_mul_avg (lev n r),lev_card]
  ring

theorem extension_marginal (hX : ∀ a, (X a).card ≤ u) (hu : u ≤ j) (hy : y.card = j)
    (hB : 0 < Fintype.card α) :
    ∑ a, Route.step (X a) j y =
      (Fintype.card α:ℝ) * (1 + delta u (Fintype.card α) (counts X) y) / n.choose j := by
  have p : (0:ℝ) < Fintype.card α := by exact_mod_cast hB
  have q : (0:ℝ) < n.choose j := Nat.cast_pos.mpr (Nat.choose_pos (hy ▸ cube_card_le y))
  rw [delta_step hX hu hy]
  field_simp

end Furedi.ExactFlow
