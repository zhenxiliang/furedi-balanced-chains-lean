import FCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rank-prefix inequalities imply the weighted Hall inequalities. The
induction keeps the largest fraction in the source ranks seen so far. -/
noncomputable section
open Finset
open scoped Classical
namespace Furedi.U

private lemma weighted_aux (a b : ℕ → ℕ) (f v : ℕ → ℝ) (m : ℕ)
    (cum : ∀ j, j < m → (∑ i ∈ range (j+1), b i) ≤ ∑ i ∈ range j, a i)
    (nn : ∀ j, j < m → 0 ≤ v j)
    (bound : ∀ i j, i < j → j < m → (b j:ℝ)*f i ≤ v j) :
    ∃ t : ℝ, (t=0 ∨ ∃ i, i<m ∧ t=f i) ∧
      (∑ i ∈ range m, (a i:ℝ)*f i) ≤ (∑ i ∈ range m, v i) +
        ((↑(∑ i ∈ range m, a i):ℝ) - ↑(∑ i ∈ range m, b i))*t := by
  induction m with
  | zero => exact ⟨0,Or.inl rfl,by simp⟩
  | succ m ih =>
    obtain ⟨t,ht,hu⟩ := ih (fun j hj => cum j (by omega)) (fun j hj => nn j (by omega))
      (fun i j hij hj => bound i j hij (by omega))
    have hv : (b m:ℝ)*t ≤ v m := by
      rcases ht with e|⟨i,hi,e⟩
      · rw [e,mul_zero]; exact nn _ (by omega)
      · rw [e]; exact bound _ _ hi (by omega)
    refine ⟨max t (f m),?_,?_⟩
    · rcases max_choice t (f m) with h|h
      · rw [h]
        rcases ht with h0|⟨i,hi,h1⟩
        · exact Or.inl h0
        · exact Or.inr ⟨i,by omega,h1⟩
      · exact Or.inr ⟨m,by omega,h⟩
    · have ha : (↑(∑ i ∈ range (m+1), b i):ℝ) ≤ ↑(∑ i ∈ range m, a i) :=
        Nat.cast_le.mpr (cum _ (by omega))
      have hb := mul_le_mul_of_nonneg_left (le_max_left t (f m)) (sub_nonneg.mpr ha)
      have hc := mul_le_mul_of_nonneg_left (le_max_right t (f m)) (Nat.cast_nonneg (α:=ℝ) (a m))
      simp only [sum_range_succ,Nat.cast_add] at hb ⊢
      linarith only [hu,hv,hb,hc]

lemma weighted (a b : ℕ → ℕ) (f v : ℕ → ℝ) (n : ℕ) (T : ℝ)
    (cum : ∀ j, j ≤ n → (∑ i ∈ range (j+1), b i) ≤ ∑ i ∈ range j, a i)
    (nn : ∀ j, j ≤ n → 0 ≤ v j)
    (bound : ∀ i j, i < j → j ≤ n → (b j:ℝ)*f i ≤ v j)
    (hT : 0 ≤ T) (hT' : ∀ i, i ≤ n → f i ≤ T) :
    (∑ i ∈ range (n+1), (a i:ℝ)*f i) ≤ (∑ i ∈ range (n+1), v i) +
      ((↑(∑ i ∈ range (n+1), a i):ℝ) - ↑(∑ i ∈ range (n+1), b i))*T := by
  obtain ⟨t,ht,hu⟩ := weighted_aux a b f v (n+1) (fun j hj => cum j (by omega))
    (fun j hj => nn j (by omega)) (fun i j hij hj => bound i j hij (by omega))
  have ha : (∑ i ∈ range (n+1), b i) ≤ ∑ i ∈ range (n+1), a i :=
    (cum _ le_rfl).trans (by rw [sum_range_succ]; omega)
  apply hu.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Nat.cast_le.mpr ha))
  rcases ht with e|⟨i,hi,e⟩
  · rw [e]; exact hT
  · rw [e]; exact hT' i (by omega)

/-- A perfect matching on two finsets, together with both total functions
representing the two directions of the matching. -/
structure Perfect {α : Type} (X Y : Finset α) (r : α → α → Prop) where
  f : α → α
  g : α → α
  forward : ∀ x ∈ X, f x ∈ Y ∧ r x (f x)
  backward : ∀ y ∈ Y, g y ∈ X ∧ r (g y) y
  left : ∀ x ∈ X, g (f x) = x
  right : ∀ y ∈ Y, f (g y) = y

namespace Perfect
variable {α : Type} {X Y : Finset α} {r : α → α → Prop}

lemma inj (p : Perfect X Y r) : Set.InjOn p.f ↑X := by
  intro x hx y hy he
  exact (p.left _ hx).symm.trans ((congrArg p.g he).trans (p.left _ hy))

lemma rev_inj (p : Perfect X Y r) : Set.InjOn p.g ↑Y := by
  intro x hx y hy he
  exact (p.right _ hx).symm.trans ((congrArg p.f he).trans (p.right _ hy))

lemma obtain_of_hall (hc : X.card = Y.card)
    (hall : ∀ T : Finset α, T ⊆ X → ∀ V : Finset α,
      (∀ x ∈ T, ∀ y ∈ Y, r x y → y ∈ V) → T.card ≤ V.card) :
    Nonempty (Perfect X Y r) := by
  let t (x : ↥X) := Y.filter (r x.val)
  have h : ∀ U : Finset ↥X, U.card ≤ (U.biUnion t).card := by
    intro U
    rw [← card_image_of_injective U Subtype.val_injective]
    apply hall
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact z.property
    · intro x hx y hy he
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hy,he⟩⟩
  obtain ⟨F,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp h
  let f (x : α) := if h : x ∈ X then F ⟨x,h⟩ else x
  have forward : ∀ x ∈ X, f x ∈ Y ∧ r x (f x) := by
    intro x hx
    dsimp only [f]
    rw [dif_pos hx]
    exact mem_filter.mp (mem ⟨x,hx⟩)
  have hinj : Set.InjOn f ↑X := by
    intro x hx y hy he
    change x ∈ X at hx
    change y ∈ X at hy
    dsimp only [f] at he
    rw [dif_pos hx,dif_pos hy] at he
    exact congrArg Subtype.val (inj he)
  have he : X.image f = Y := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (forward x hx).1
    · rw [card_image_iff.mpr hinj,hc]
  have pre (y : α) (hy : y ∈ Y) : ∃ x ∈ X, f x = y := mem_image.mp (he.symm ▸ hy)
  let g (y : α) := if h : y ∈ Y then Classical.choose (pre y h) else y
  have hg (y : α) (hy : y ∈ Y) : g y ∈ X ∧ f (g y) = y := by
    dsimp only [g]
    rw [dif_pos hy]
    exact Classical.choose_spec (pre y hy)
  refine ⟨f,g,forward,?_,?_,fun y hy => (hg y hy).2⟩
  · intro y hy
    obtain ⟨h1,h2⟩ := hg y hy
    have he2 := (forward (g y) h1).2
    rw [h2] at he2
    exact ⟨h1,he2⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := hg (f x) (forward x hx).1
    exact hinj h1 hx h2

end Perfect
end Furedi.U
