import XSTop

/-! Distinct empty requests at unused tops give a single zero-family.
When later zeros are allowed the entire family is below the top rank. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer
open FiniteTable Rewire

variable {n m q h u t k d K : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
namespace Short
noncomputable section
variable [Fintype R] [Fintype J]

private lemma outside_primary {A : Type} [Fintype A] {τ : A → ℕ} {top : R ↪ A} {x : A}
    (hx : x ∈ reserve τ top q q) (i : R) : top i ≠ x :=
  fun e => (mem_filter.mp hx).2.2 (mem_image.mpr ⟨i,mem_univ _,e⟩)

lemma single_zero (S : Slots b q J) (hu : S.Unique)
    (only : ∀ j, S.Fresh 0 j → (S.tile j).paired → j ∈ Set.range S.start)
    (x : Site b q) : weight S.kind S.primary S.rep q x ≤ 1 := by
  have first (j : J) (h : Sum.inl j ∈ reserve S.kind S.primary q q) :
      ¬(S.tile j).paired := by
    have f := S.fresh_of_reserve h
    rw [Nat.sub_self] at f
    intro p
    obtain ⟨i,e⟩ := only j f p
    exact outside_primary h i (congrArg Sum.inl e)
  apply card_le_one.mpr
  intro a ha c hc
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hc,ec⟩ := mem_filter.mp hc
  have u := hu _ _ _ (S.fresh_of_reserve ha) (S.fresh_of_reserve hc) (ea.trans ec.symm)
  apply S.color_inj u
  rcases a with j|j <;> rcases c with k|k
  · rfl
  · change j = k.val at u
    exact (first j ha (u.symm ▸ k.property)).elim
  · change j.val = k at u
    exact (first k hc (u ▸ j.property)).elim
  rfl

namespace Placement
variable {G : Grid b q h style J} (P : Placement G long d) (v : ∀ i, b i ≤ q)

omit [Fintype R] [Fintype J] in
lemma top_rank (s : style = false) (j : J ⊕ Fin d)
    (hj : (P.slots v).Fresh 0 j) : ((P.slots v).mark j).rank = q := by
  cases j with
  | inl j =>
    obtain ⟨i,rfl,_⟩ := P.used_top v s hj
    exact congrArg Site.rank (G.spot_top v i)
  | inr _ => rfl

omit [Fintype R] [Fintype J] in
lemma below_rank (hq : 0 < q) (s : style = true) (j : J ⊕ Fin d)
    (hj : (P.slots v).Fresh 0 j) : ((P.slots v).mark j).rank < q := by
  cases j with
  | inl j =>
    have e := G.mode j ((P.real_slot v _ _).mp hj)
    rw [if_pos s] at e
    change (G.spot v j).rank < q
    rw [G.spot_first _ _ (P.real_pos v hj),Run.first,Run.point_rank]
    dsimp only
    omega
  | inr i =>
    have := (P.empty (Nat.zero_lt_of_lt i.isLt)).2
    simp [s] at this

lemma special (hq : 0 < q) :
    let S := P.slots v
    (∀ x : Site b q, x.rank = q → weight S.kind S.primary S.rep q x = 0) ∨
      ((∀ x, weight S.kind S.primary S.rep q x ≤ 1) ∧
        (∀ x : Site b q, x.rank < q → weight S.kind S.primary S.rep q x = 0)) := by
  let S := P.slots v
  by_cases s : style = true
  · left
    intro x hx
    apply S.special_zero
    intro j hj e
    have a := P.below_rank v hq s j hj
    rw [e,hx] at a
    exact lt_irrefl _ a
  · have s : style = false := by simp [s]
    right
    constructor
    · apply single_zero S (P.unique v)
      rintro (j|i) hj p
      · obtain ⟨r,e,_⟩ := P.used_top v s hj
        exact ⟨r,congrArg Sum.inl e⟩
      exact (Bool.false_ne_true p).elim
    intro x hx
    apply S.special_zero
    intro j hj e
    have a := P.top_rank v s j hj
    rw [e] at a
    exact hx.ne a

lemma tickets (z : Header n m q h K d long style) (I : Inventory n q b)
    (hc : ∀ t<h, (∑ j, (G.tile j).hits t) + (if t=0 then d else 0) = demand n q t) :
    let S := P.slots I.born
    ShortTickets n m h b S.kind S.primary S.rep := by
  let S := P.slots I.born
  have h₀ : 0 < h := by have := z.types;omega
  have bound : ∀ j, (S.tile j).fits h := by
    rintro (j|i)
    · exact G.bound j
    exact Tile.fits_iff.mpr ⟨h₀,h₀⟩
  refine ⟨z.dim,z.odd,z.cut,h₀,I,S.kind_lt bound,G.zero,G.spot_top _,?_,
    fun u _ => S.twice (P.unique _) u,P.special _ (by have := z.room;omega)⟩
  intro t ht
  rw [S.hits,Fintype.sum_sum_type]
  have e : (∑ i : Fin d, ((Tile.one 0).hits t)) = (if t=0 then d else 0) := by
    by_cases hz : t=0 <;> simp [Tile.hits,Tile.left,Tile.paired,hz,eq_comm]
  exact (congrArg ((∑ j, (G.tile j).hits t) + ·) e).trans (hc t ht)

end Placement
end
end Short

end Furedi.Outer
