import DetFiber

/-!
# Concentrating the cost of a full repeat

A proper subset of the free letters pays for every repeated query.
In the only tight case all ten internal slots are repeated. In that
case slot four already reveals the four free letters up to their order.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 900000
variable {n r : ℕ} {d : Path n} {F G : Finset (Path n)} {L K : Finset Letter}
  {T : Finset Slot} {a : Slot} {x : Cube n} {S : Finset (Cube n)}
namespace Fiber

lemma full_or_save (h : Fiber r F L a x T) (hd : d ∈ F)
    (ho : ¬ Disjoint (query T d) S) :
    12*(query T d ∩ S).card + 20 ≤ 32*(hit L x S d).card ∨
    (L.card=4 ∧ L ⊆ support L a 4 ∧ loc d 4 ∈ S) := by
  have hk : hit L x S d ⊆ L := filter_subset _ _
  by_cases hall : L ⊆ hit L x S d
  · rw [Subset.antisymm hk hall]
    have ub := card_le_card (inter_subset_left (s₁:=query T d) (s₂:=S))
    have q := query_card (h.valid hd) T
    rcases h.cases with c|⟨c,b,m,u⟩
    · left; have := h.queries; omega
    by_cases k : (query T d ∩ S).card < 10
    · left;omega
    have eq := eq_of_subset_of_card_le
      (inter_subset_left (s₁:=query T d) (s₂:=S)) (by omega)
    have v : loc d 4 ∈ query T d := mem_image_of_mem _ m
    rw [←eq] at v
    exact Or.inr ⟨c,u,(mem_inter.mp v).2⟩
  have hp := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp ho)
  have hu : (query T d ∩ S).card ≤ (hit L x S d).card := by
    apply le_trans _ (h.sparse _ ⟨hk,hall⟩)
    rw [← filter_mem_eq_inter,query,filter_image,card_image_of_injective _ (loc_injective (h.valid hd))]
    apply card_le_card
    intro t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,h.support_hit hd _ hs⟩
  left;omega

lemma key_count (h : Fiber r F L a x T) (c : L.card = 4)
    (sub : L ⊆ support L a 4) (hg : G ⊆ F) (y : Cube n)
    (he : ∀ d ∈ G, loc d 4 = y) : G.card ≤ 7^4 := by
  by_cases p : G.Nonempty
  · have small : (y ∆ x).card ≤ 7 := by
      obtain ⟨u,hu⟩ := p
      rw [←he _ hu,←h.base _ (hg hu),loc_diff (h.valid (hg hu)),card_map]
      exact (card_le_univ _).trans (by simp [Letter])
    have fit (u : ↥G) (i : L) : u.val.2 i.val ∈ y ∆ x := by
      rw [←he _ u.property,←h.base _ (hg u.property),loc_diff (h.valid (hg u.property)),mem_map']
      exact (mem_inter.mp (sub i.property)).1
    let f : ↥G → (↥L → ↥(y ∆ x)) := fun u i => ⟨u.val.2 i.val,fit u i⟩
    have inj : Function.Injective f := by
      intro u v eq
      exact Subtype.ext (h.recover (hg u.property) (hg v.property)
        (fun i hi => congrArg Subtype.val (congrFun eq ⟨i,hi⟩)))
    have le := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fun,Fintype.card_coe,c] at le
    exact le.trans (Nat.pow_le_pow_left small _)
  rw [not_nonempty_iff_eq_empty.mp p,card_empty];omega

lemma repeat_count (h : Fiber r F L a x T) (hg : G ⊆ F)
    (hits : ∀ d ∈ G, L.card=4 ∧ L ⊆ support L a 4 ∧ loc d 4 ∈ S)
    (hs : S.card ≤ 11*6400) : G.card ≤ 2^29 := by
  by_cases p : G.Nonempty
  · obtain ⟨d,hd⟩ := p
    obtain ⟨l,u,_⟩ := hits d hd
    let pieces := fun y => G.filter (fun e => loc e 4 = y)
    have sub : G ⊆ S.biUnion pieces := fun e he =>
      mem_biUnion.mpr ⟨loc e 4,(hits e he).2.2,mem_filter.mpr ⟨he,rfl⟩⟩
    apply (card_le_card sub).trans
    exact (card_biUnion_le_card_mul S pieces (7^4) (fun y _ =>
      h.key_count l u ((filter_subset _ _).trans hg) y (fun e he => (mem_filter.mp he).2))).trans
        (by omega)
  rw [not_nonempty_iff_eq_empty.mp p,card_empty];omega

end Fiber
end
end Furedi.Det
