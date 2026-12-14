import XSInput

/-!
# Free top representatives

A rod whose first tile has a second zero label already supplies one
extra request on its top. Every other rod is available for one empty
fixed request. Counting type-zero labels alone proves there is room.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer
open FiniteTable Rewire

variable {n m q h u t k d K : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
namespace Short
noncomputable section

variable (G : Grid b q h style J)

def busy (i : R) : Prop :=
  (G.tile (G.start i)).paired ∧ (G.tile (G.start i)).right = 0

structure Placement (long : Bool) (d : ℕ) where
  index : Fin d ↪ {i // ¬ busy G i}
  empty : 0 < d → long = false ∧ style = false

lemma top_hits (i : R) :
    (G.tile (G.start i)).hits 0 = 1 + if busy G i then 1 else 0 := by
  simp [Tile.hits,G.zero,busy]

lemma free [Fintype R] [Fintype J] (v : Inventory n q b)
    (space : n.choose (q+1) ≤ 2*n.choose q)
    (total : (∑ j, (G.tile j).hits 0) + d = n.choose (q+1))
    (empty : 0 < d → long = false ∧ style = false) :
    Nonempty (Placement G long d) := by
  have size : Fintype.card R = n.choose q := by
    rw [← v.count q le_rfl]
    unfold Live
    rw [Fintype.card_subtype,filter_true_of_mem (fun i _ => v.born i),card_univ]
  have low : (∑ i, (G.tile (G.start i)).hits 0) ≤ ∑ j, (G.tile j).hits 0 := by
    rw [← sum_image (f:=fun j => (G.tile j).hits 0) G.start.injective.injOn]
    exact sum_le_sum_of_subset (subset_univ _)
  simp only [top_hits,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at low
  have slots : Fintype.card (Fin d) ≤ Fintype.card {i // ¬ busy G i} := by
    rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_subtype,card_filter]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le slots
  exact ⟨⟨f,empty⟩⟩

namespace Placement
variable {G} (P : Placement G long d) (v : ∀ i, b i ≤ q)

def site (i : Fin d) : Site b q := Site.top v (P.index i).val

lemma inj : Function.Injective (P.site v) := fun _ _ e =>
  P.index.injective (Subtype.ext (congrArg Site.rod e))

def runs : J ⊕ Fin d → Run b q :=
  Sum.elim G.run (fun i => ⟨(P.index i).val,0,0,Nat.zero_le _⟩)

def slots : Slots b q (J ⊕ Fin d) where
  tile := Sum.elim G.tile (fun _ => .one 0)
  mark := Sum.elim (G.spot v) (P.site v)
  start := ⟨fun i => .inl (G.start i),fun _ _ e => G.start.injective (Sum.inl.inj e)⟩

lemma real_slot (j : J) (t : ℕ) :
    (P.slots v).Fresh t (.inl j) ↔
      ((G.tile j).left = t ∧ j ∉ Set.range G.start) ∨
      ((G.tile j).paired ∧ (G.tile j).right = t) := by
  simp [Slots.Fresh,slots,Set.mem_range]

lemma real_pos {j : J} (hj : (P.slots v).Fresh t (.inl j)) : 0 < (G.run j).len :=
  G.positive j (((P.real_slot v j t).mp hj).imp And.right And.left)

lemma virtual_zero {i : Fin d} (hi : (P.slots v).Fresh t (.inr i)) : t = 0 := by
  simpa [Slots.Fresh,slots,Tile.left,Tile.paired,eq_comm] using hi

lemma used_top (s : style = false) {j : J} (hj : (P.slots v).Fresh 0 (.inl j)) :
    ∃ i, G.start i = j ∧ busy G i := by
  have e := (P.real_slot v _ _).mp hj
  have a := G.mode j e
  simp only [s,Bool.false_eq_true,if_false] at a
  obtain ⟨i,rfl⟩ := a
  exact ⟨i,rfl,e.resolve_left (fun z => z.2 ⟨i,rfl⟩)⟩

lemma fresh_disjoint {j : J} {i : Fin d} (hj : (P.slots v).Fresh 0 (.inl j)) :
    G.spot v j ≠ P.site v i := by
  obtain ⟨a,rfl,e⟩ := P.used_top v (P.empty (Nat.zero_lt_of_lt i.isLt)).2 hj
  rw [G.spot_top]
  intro h
  have he : a = (P.index i).val := congrArg Site.rod h
  exact (P.index i).property (he ▸ e)

lemma unique : (P.slots v).Unique := by
  rintro t (j|i) (k|a) hj hk e
  · change G.spot v j = G.spot v k at e
    have h := (G.run j).mem_first (P.real_pos v hj)
    have g := (G.run k).mem_first (P.real_pos v hk)
    rw [G.spot_first _ j (P.real_pos v hj),G.spot_first _ k (P.real_pos v hk)] at e
    rw [e] at h
    obtain ⟨r,u⟩ := (G.run j).interval h
    obtain ⟨s,w⟩ := (G.run k).interval g
    exact congrArg Sum.inl (G.separate j k (r.symm.trans s) _ u w)
  · have z := P.virtual_zero v hk
    subst t
    exact (P.fresh_disjoint v hj e).elim
  · have z := P.virtual_zero v hj
    subst t
    exact (P.fresh_disjoint v hk e.symm).elim
  exact congrArg Sum.inr (P.inj v e)

lemma separate : ∀ j k, (P.runs j).rod = (P.runs k).rod →
    ∀ u, (P.runs j).Contains u → (P.runs k).Contains u → j = k := by
  rintro (j|i) (k|a) e u hj hk
  · exact congrArg Sum.inl (G.separate j k e u hj hk)
  · exact (Nat.not_lt_zero _ hk.2).elim
  · exact (Nat.not_lt_zero _ hj.2).elim
  · exact (Nat.not_lt_zero _ hj.2).elim

lemma valid (lengths : ∀ j, (G.run j).len = (G.tile j).len long) :
    let S := P.slots v
    (Cuts.simple P.runs).Valid S.token S.kind S.rep S.pairs long := by
  let S := P.slots v
  apply Cuts.simple_valid _ S.token_valid S.token_unique
  · intro j
    rw [S.token_len]
    cases j with
    | inl j => exact lengths j
    | inr i =>
      change 0 = (Tile.one 0).len long
      rw [(P.empty (Nat.zero_lt_of_lt i.isLt)).1]
      rfl
  intro j a ha hj
  change S.mark (S.slot a) = _
  rw [(S.token_uses j a).mp ha]
  cases j with
  | inl j => exact G.spot_first v j hj
  | inr _ => exact (Nat.lt_irrefl 0 hj).elim

end Placement
end
end Short

end Furedi.Outer
