import EXDefs

/-! Cardinalities of the two edge samples and of the distance shells. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
set_option maxHeartbeats 800000

lemma outside_split (x : Cube n) (h : z ⊆ y) :
    (x \ z).card = (x \ y).card + (x ∩ (y \ z)).card := by
  have e : x \ z = (x \ y) ∪ (x ∩ (y \ z)) := by
    ext a
    have hy : a ∈ z → a ∈ y := @h a
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  rw [e,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb =>
    (mem_sdiff.mp ha).2 (mem_sdiff.mp (mem_inter.mp hb).2).1

private lemma slice_card {w : Cube n} (hz : z ⊆ y) (hw : w ⊆ y \ z)
    (hi : i + w.card ≤ r) :
    ((lev n r).filter fun x => (x \ y).card = i ∧ x ∩ (y \ z) = w).card =
      z.card.choose (r-(i+w.card)) * (n-y.card).choose i := by
  have cc : yᶜ.card = n-y.card := by rw [card_compl,Fintype.card_fin]
  rw [← cc,← card_powersetCard,← card_powersetCard,← card_product]
  have join {p q : Cube n} (hp : p ⊆ z) (hq : q ⊆ yᶜ) :
      (p ∪ q ∪ w) ∩ z = p ∧ (p ∪ q ∪ w) \ y = q ∧
        (p ∪ q ∪ w) ∩ (y \ z) = w := by
    refine ⟨?_,?_,?_⟩ <;> ext a <;>
      have hz' : a ∈ z → a ∈ y := @hz a
      <;> have hp' : a ∈ p → a ∈ z := @hp a
      <;> have hq' : a ∈ q → a ∉ y := fun h => mem_compl.mp (hq h)
      <;> have hw' : a ∈ w → a ∈ y ∧ a ∉ z := fun h => mem_sdiff.mp (hw h)
      <;> simp only [mem_union,mem_inter,mem_sdiff] <;> tauto
  apply card_bij' (fun x _ => (x ∩ z, x \ y)) (fun p _ => p.1 ∪ p.2 ∪ w)
  · intro x hx
    obtain ⟨hx,hy,hwx⟩ := mem_filter.mp hx
    rw [in_lev] at hx
    have a := card_inter_add_card_sdiff x z
    rw [outside_split x hz,hy,hwx,hx] at a
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,by dsimp only; omega⟩,
      mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,hy⟩⟩
  · rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨hp,hpc⟩ := mem_powersetCard.mp hp
    obtain ⟨hq,hqc⟩ := mem_powersetCard.mp hq
    dsimp only at hp hq hpc hqc ⊢
    obtain ⟨ep,eq,ew⟩ := join hp hq
    have a := card_inter_add_card_sdiff (p ∪ q ∪ w) z
    rw [ep,outside_split _ hz,eq,ew,hpc,hqc] at a
    exact mem_filter.mpr ⟨in_lev.mpr (by omega),
      by rw [eq,hqc],ew⟩
  · intro x hx
    have h := (mem_filter.mp hx).2.2
    change x ∩ z ∪ x \ y ∪ w = x
    rw [← h]
    ext a
    simp only [mem_inter,mem_sdiff,mem_union]
    tauto
  · rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    have e := join (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hq).1
    exact Prod.ext e.1 e.2.1

lemma shell_card (y : Cube n) (hi : i ≤ r) :
    (shell r i y).card = y.card.choose (r-i) * (n-y.card).choose i := by
  simpa [shell] using slice_card (z:=y) (y:=y) (r:=r) (i:=i) Subset.rfl
    (empty_subset _) (by simpa)

lemma testA_card (h : (z,y) ∈ edges n u) (hi : i < min r (n-(u+1))) (hr : r ≤ u) :
    (testA r i z y).card = u.choose (u+1-r+i) * (n-(u+1)).choose i := by
  obtain ⟨hz,hy,hzy⟩ := in_edges.mp h
  dsimp only at hz hy hzy
  have c : (y \ z).card = 1 := by rw [card_sdiff hzy,hy,hz]; omega
  have e : testA r i z y =
      ((lev n r).filter fun x => (x \ y).card = i ∧ x ∩ (y \ z) = y \ z) := by
    ext x
    simp only [mem_testA,mem_filter,in_lev,outside_split _ hzy]
    constructor
    · rintro ⟨a,b,d⟩
      exact ⟨a,d,eq_of_subset_of_card_le inter_subset_right (by omega)⟩
    · rintro ⟨a,b,d⟩
      exact ⟨a,by rw [b,d,c],b⟩
  rw [e,slice_card hzy Subset.rfl (by omega),hz,hy,c,
    Nat.choose_symm_of_eq_add (show u = (r-(i+1)) + (u+1-r+i) by omega)]

lemma testB_card (h : (z,y) ∈ edges n u) (hi : i < min r (n-(u+1))) (hr : r ≤ u) :
    (testB r i z y).card = u.choose (u+1-r+i) * (n-(u+1)).choose (i+1) := by
  obtain ⟨hz,hy,hzy⟩ := in_edges.mp h
  dsimp only at hz hy hzy
  have e : testB r i z y =
      ((lev n r).filter fun x => (x \ y).card = i+1 ∧ x ∩ (y \ z) = ∅) := by
    ext x
    simp only [mem_testB,mem_filter,in_lev,outside_split _ hzy,← card_eq_zero]
    omega
  rw [e,slice_card hzy (empty_subset _) (by simp only [card_empty]; omega),hz,hy,
    card_empty,add_zero,Nat.choose_symm_of_eq_add (show u = (r-(i+1)) + (u+1-r+i) by omega)]

end Furedi.ExactFlow
