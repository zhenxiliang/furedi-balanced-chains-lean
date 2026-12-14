import DetShape

/-!
# Overlap patterns
Collect all the bounded symmetric differences with the base vertex
in a pool of at most 2²⁰ actual coordinates. Split the choices according
to the subset of free letters whose values land in this pool. This
avoids choosing an ordering of the old queries.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical symmDiff
noncomputable section

variable {n r : ℕ} {d d' : Path n} {F : Finset (Path n)} {L K : Finset Letter}
  {T : Finset Slot} {a : Slot} {x : Cube n} {S : Finset (Cube n)}

/-- Common assumptions for a fibre of one of the two tests. -/
structure Fiber (r : ℕ) (F : Finset (Path n)) (L : Finset Letter) (a : Slot)
    (x : Cube n) (T : Finset Slot) : Prop where
  valid : F ⊆ paths n r
  base : ∀ d ∈ F, loc d a = x
  recover : ∀ ⦃d⦄, d ∈ F → ∀ ⦃d'⦄, d' ∈ F → (∀ i ∈ L, d.2 i = d'.2 i) → d = d'
  dimension : L.card ≤ 6
  queries : T.card ≤ 11
  cases : L.card = 6 ∨ (L.card = 4 ∧ T.card = 10 ∧ (4:Slot) ∈ T ∧ L ⊆ support L a 4)
  slack : 12*T.card + 8 ≤ 32*L.card
  sparse : Sparse L a T

theorem bottom_fiber (r : ℕ) (z : Quad n) :
    Fiber r (bottomSet r z) spare 13 z.1.1 inner where
  valid := filter_subset _ _
  base _ hd := congrArg (fun t : Quad n => t.1.1) (mem_filter.mp hd).2
  recover _ hd _ hd' := bottom_inj hd hd'
  dimension := by rw [spare_card]; decide
  queries := by rw [inner_card.1]; decide
  cases := Or.inr ⟨spare_card,inner_card.1,by decide +kernel,by decide +kernel⟩
  slack := by rw [inner_card.1,spare_card]
  sparse := inner_sparse

theorem top_fiber (r : ℕ) (w : Edge n) (j : Step) (b : Fin 3) :
    Fiber r (topSet r w j) (free j) (lo j) w.1 (other j b) where
  valid := filter_subset _ _
  base _ hd := congrArg Prod.fst (mem_filter.mp hd).2
  recover _ hd _ hd' := top_inj hd hd'
  dimension := (free_card j).le
  queries := by rw [(other_card j b).1]; split <;> decide
  cases := Or.inl (free_card j)
  slack := by rw [(other_card j b).1,free_card]; split <;> decide
  sparse := other_sparse _ _

theorem Fiber.card_le (h : Fiber r F L a x T) : F.card ≤ n^L.card := by
  let f : F → L → Fin n := fun d i => d.1.2 i.1
  have hi : Function.Injective f := by
    intro d d' he
    apply Subtype.ext
    apply h.recover d.2 d'.2
    intro i hi
    exact congrFun he ⟨i,hi⟩
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f hi

def pool (x : Cube n) (S : Finset (Cube n)) : Cube n :=
  S.biUnion fun v => if (v ∆ x).card ≤ 7 then v ∆ x else ∅

theorem pool_card (x : Cube n) (hs : S.card ≤ 11*6400) : (pool x S).card ≤ 2^20 := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ 7 ?_).trans
  · rw [smul_eq_mul]
    omega
  intro v _
  split
  · assumption
  · simp

def hit (L : Finset Letter) (x : Cube n) (S : Finset (Cube n)) (d : Path n) :=
  L.filter fun i => d.2 i ∈ pool x S

theorem Fiber.support_hit (h : Fiber r F L a x T) (hd : d ∈ F)
    (t : Slot) (ht : loc d t ∈ S) : support L a t ⊆ hit L x S d := by
  intro i hi
  obtain ⟨hi,hl⟩ := mem_inter.mp hi
  apply mem_filter.mpr
  refine ⟨hl,mem_biUnion.mpr ⟨_,ht,?_⟩⟩
  rw [← h.base _ hd, loc_diff (h.valid hd)]
  have hs : ((mask t ∆ mask a).map d.2).card ≤ 7 := by
    rw [card_map]
    exact (card_le_univ _).trans (by simp [Letter])
  rw [if_pos hs,mem_map']
  exact hi

/-- If at least one query overlaps, the reduction in free coordinates
pays for the repeated selection probabilities and saves another n^(1/4). -/
theorem Fiber.saving (h : Fiber r F L a x T) (hd : d ∈ F)
    (ho : ¬ Disjoint (query T d) S) :
    12 * (query T d ∩ S).card + 8 ≤ 32 * (hit L x S d).card := by
  have hk : hit L x S d ⊆ L := filter_subset _ _
  by_cases hall : L ⊆ hit L x S d
  · rw [Subset.antisymm hk hall]
    apply le_trans _ h.slack
    have hu := card_le_card (inter_subset_left (s₁ := query T d) (s₂ := S))
    rw [query_card (h.valid hd)] at hu
    omega
  have hp := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp ho)
  have hu : (query T d ∩ S).card ≤ (hit L x S d).card := by
    apply le_trans _ (h.sparse _ ⟨hk,hall⟩)
    rw [← filter_mem_eq_inter,query,filter_image,card_image_of_injective _ (loc_injective (h.valid hd))]
    apply card_le_card
    intro t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,h.support_hit hd _ hs⟩
  omega

theorem Fiber.restricted (h : Fiber r F L a x T) {G : Finset (Path n)}
    (hg : G ⊆ F) (he : ∀ d ∈ G, hit L x S d = K) :
    G.card ≤ (pool x S).card^K.card * n^(L.card-K.card) := by
  have inpool (d : G) (i : K) : d.1.2 i.1 ∈ pool x S := by
    have hmem : i.1 ∈ hit L x S d.1 := by simpa only [he _ d.2] using i.2
    exact (mem_filter.mp hmem).2
  let f : G → (K → pool x S) × ((L \ K : Finset Letter) → Fin n) :=
    fun d => (fun i => ⟨_,inpool d i⟩, fun i => d.1.2 i.1)
  have inj : Function.Injective f := by
    intro d d' hf
    apply Subtype.ext
    apply h.recover (hg d.2) (hg d'.2)
    intro i hi
    by_cases hk : i ∈ K
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst hf) ⟨i,hk⟩)
    · exact congrFun (congrArg Prod.snd hf) ⟨i,mem_sdiff.mpr ⟨hi,hk⟩⟩
  by_cases hne : G.Nonempty
  · obtain ⟨d,hd⟩ := hne
    have hk : K ⊆ L := by rw [← he _ hd]; exact filter_subset _ _
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_prod,
      card_sdiff hk] using Fintype.card_le_of_injective f inj
  · simp [not_nonempty_iff_eq_empty.mp hne]

end
end Furedi.Det
