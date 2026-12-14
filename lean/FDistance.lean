import FGraph
/-! Boolean distance and the number of neighbours moving towards a fixed label. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
set_option maxHeartbeats 1200000
variable {n r t : ℕ} {x y z : Cube n} {i : Fin n}

def gapset (x z : Cube n) := (x \ z) ∪ (z \ x)
def gap (x z : Cube n) := (gapset x z).card
def toggle (x : Cube n) (i : Fin n) := if i ∈ x then x.erase i else insert i x

theorem gap_injective (x : Cube n) : Function.Injective (gapset x) := by
  intro u v e
  ext k
  have q := Iff.of_eq (congrArg (fun T => k ∈ T) e)
  simp only [gapset,mem_union,mem_sdiff] at q
  tauto

@[simp] theorem gap_eq_zero : gap x y = 0 ↔ x = y := by
  rw [gap,card_eq_zero]
  have t : gapset x x = ∅ := by simp [gapset]
  exact ⟨fun h => ((gap_injective x) (h.trans t.symm)).symm,fun h => h ▸ t⟩

theorem toggle_gap (x z : Cube n) (i : Fin n) :
    gapset (toggle x i) z = toggle (gapset x z) i := by
  ext k
  by_cases e : k = i
  · subst k
    by_cases hx : i ∈ x <;> by_cases hz : i ∈ z <;> simp [toggle,gapset,hx,hz]
  unfold toggle
  split <;> split <;> simp [gapset,e]

theorem up_one (h : x ⊆ y) (sz : y.card = x.card+1) :
    ∃ i, i ∉ x ∧ y = insert i x := by
  obtain ⟨i,hy,hx⟩ := exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨h,fun p => by rw [p] at sz;omega⟩)
  exact ⟨i,hx,(eq_of_subset_of_card_le (insert_subset hy h) (by
    rw [card_insert_of_not_mem hx,sz])).symm⟩

theorem near_toggle (h : y ∈ near r x) : ∃ i, y = toggle x i := by
  rcases near_pair h with ⟨a,b,e⟩|⟨a,b,e⟩
  · obtain ⟨i,hi,eq⟩ := up_one e (by omega)
    exact ⟨i,by rw [toggle,if_neg hi,eq]⟩
  obtain ⟨i,hi,eq⟩ := up_one e (by omega)
  exact ⟨i,by rw [eq,toggle,if_pos (mem_insert_self _ _),erase_insert hi]⟩

theorem gap_next (h : y ∈ near r x) (z : Cube n) :
    gap y z = gap x z + 1 ∨ gap x z = gap y z + 1 := by
  obtain ⟨i,rfl⟩ := near_toggle h
  unfold gap
  rw [toggle_gap,toggle]
  split
  · rename_i hi
    rw [card_erase_of_mem hi]
    have := card_pos.mpr (show (gapset x z).Nonempty from ⟨_,hi⟩)
    omega
  · rw [card_insert_of_not_mem (by assumption)]
    exact .inl rfl

theorem gap_less (x z : Cube n) (r : ℕ) :
    ((near r x).filter fun y => gap y z < gap x z).card ≤ gap x z := by
  have sub : ((near r x).filter fun y => gap y z < gap x z) ⊆
      (gapset x z).image (toggle x) := by
    intro y h
    obtain ⟨hy,l⟩ := mem_filter.mp h
    obtain ⟨i,rfl⟩ := near_toggle hy
    refine mem_image.mpr ⟨i,?_,rfl⟩
    by_contra ne
    unfold gap at l
    rw [toggle_gap,toggle,if_neg ne,card_insert_of_not_mem ne] at l
    omega
  exact (card_le_card sub).trans card_image_le

theorem sphere_card (x : Cube n) (t : ℕ) :
    (univ.filter fun y => gap x y = t).card ≤ n^t := by
  rw [← card_image_of_injective _ (gap_injective x)]
  have sub : (univ.filter fun y => gap x y = t).image (gapset x) ⊆ lev n t := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact in_lev.mpr (mem_filter.mp hz).2
  exact (card_le_card sub).trans (by rw [lev_card];exact Nat.choose_le_pow _ _)

end Furedi
