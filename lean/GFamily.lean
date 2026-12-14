import FMain

/-!
# Public statements in terms of subsets of Fin n
The conclusions below use only finsets, natural arithmetic and inclusion.
Neither a path at every intermediate rank nor a symmetry constraint is imposed.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi

variable {n m : ℕ} {s : Fin m → ℕ}

theorem Partitions.family (H : Partitions n m s) :
    ∃ C : Fin m → Finset (Finset (Fin n)),
      (∀ i, (C i).card = s i) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      ∀ X, ∃! i, X ∈ C i := by
  obtain ⟨f,h⟩ := H
  let C (i : Fin m) := univ.image fun j : Fin (s i) => f ⟨i,j⟩
  refine ⟨C,fun i => ?_,?_,?_⟩
  · unfold C
    rw [card_image_of_injective _ (h i).injective,card_univ,Fintype.card_fin]
  · intro i X hx Y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    rcases le_total j k with a | a
    · exact .inl ((h i).monotone a)
    exact .inr ((h i).monotone a)
  · intro X
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective X
    refine ⟨i,mem_image.mpr ⟨j,mem_univ _,rfl⟩,?_⟩
    intro k hk
    obtain ⟨v,_,he⟩ := mem_image.mp hk
    exact (Sigma.mk.inj (f.injective he)).1

theorem width_lower_bound (C : Fin m → Finset (Finset (Fin n)))
    (chain : ∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X)
    (cover : ∀ X, ∃ i, X ∈ C i) : n.choose (n/2) ≤ m := by
  choose c hc using cover
  have h : Function.Injective (fun x : ↥(lev n (n/2)) => c x.val) := by
    intro x y he
    change c x.val = c y.val at he
    apply Subtype.ext
    have eq := (in_lev.mp x.property).trans (in_lev.mp y.property).symm
    rcases chain _ _ (hc x.val) _ (he.symm ▸ hc y.val : y.val ∈ C (c x.val)) with a|a
    · exact eq_of_subset_of_card_le a eq.ge
    exact (eq_of_subset_of_card_le a eq.le).symm
  simpa only [Fintype.card_coe,lev_card,Fintype.card_fin] using
    Fintype.card_le_of_injective _ h

theorem W_positive (n : ℕ) : 0 < W n := Nat.choose_pos (Nat.div_le_self _ _)
theorem W_bounded (n : ℕ) : W n ≤ 2^n := by
  cases n with
  | zero => simp [W]
  | succ n => exact (Nat.choose_le_two_pow _ _ (Nat.succ_pos n)).le
end Furedi
