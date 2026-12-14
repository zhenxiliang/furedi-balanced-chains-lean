import DetDefs
import FBalls

/-!
# Realizing the detour template in any Boolean cube
The core is disjoint from the seven coordinates. Taking a symmetric
difference therefore recovers every coordinate involved in a query.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical symmDiff
noncomputable section

variable {n r : ℕ} {d d' : Path n} {z : Quad n} {w : Edge n} {j : Step}

@[simp] theorem mem_paths :
    d ∈ paths n r ↔ d.1.card + 3 = r ∧ ∀ i, d.2 i ∉ d.1 := by simp [paths]

@[simp] theorem mem_edges {x y : Cube n} :
    (x,y) ∈ edges n r ↔ x.card = r ∧ y.card = r+1 ∧ x ⊆ y := by
  simp [edges, and_assoc]

theorem disjoint_mask (hd : d ∈ paths n r) (t : Slot) :
    Disjoint d.1 ((mask t).map d.2) := by
  apply disjoint_right.mpr
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact (mem_paths.mp hd).2 i

theorem loc_card (hd : d ∈ paths n r) (t : Slot) :
    (loc d t).card = if isLow t then r else r + 1 := by
  rw [loc, card_union_of_disjoint (disjoint_mask hd _), card_map, mask_card]
  have h := (mem_paths.mp hd).1
  split <;> omega

theorem loc_mem (hd : d ∈ paths n r) (t : Slot) (i : Letter) :
    d.2 i ∈ loc d t ↔ i ∈ mask t := by
  simp only [loc, mem_union, (mem_paths.mp hd).2, false_or, mem_map']

theorem loc_injective (hd : d ∈ paths n r) : Function.Injective (loc d) := by
  intro t u h
  apply mask_injective
  ext i
  rw [← loc_mem hd, ← loc_mem hd, h]

theorem loc_mono {s t : Slot} (h : mask s ⊆ mask t) : loc d s ⊆ loc d t :=
  union_subset_union (Subset.refl _) (map_subset_map.mpr h)

theorem loc_diff (hd : d ∈ paths n r) (s t : Slot) :
    loc d s ∆ loc d t = (mask s ∆ mask t).map d.2 := by
  ext x
  by_cases h : ∃ i, d.2 i = x
  · obtain ⟨i,rfl⟩ := h
    simp only [mem_map', mem_symmDiff, loc_mem hd]
  · have h' (Z : Finset Letter) : x ∉ Z.map d.2 := by
      intro hx
      obtain ⟨i,_,he⟩ := mem_map.mp hx
      exact h ⟨i,he⟩
    simp [mem_symmDiff, loc, h']

theorem loc_ball (hd : d ∈ paths n r) (s t : Slot) : loc d t ∈ ball (loc d s) 7 := by
  rw [in_ball]
  change (loc d s ∆ loc d t).card ≤ 7
  rw [loc_diff hd, card_map]
  exact (card_le_univ _).trans (by simp [Letter])

theorem end_good (hd : d ∈ paths n r) : GoodQuad r (ends d) := by
  have hlo : isLow 13 := by decide
  have hhi : ¬ isLow 12 := by decide
  have ha : ¬ isLow 0 := by decide
  have hb : isLow 11 := by decide
  simp only [GoodQuad, ends, mem_edges, upper, lower, mem_filter, in_lev, loc_card hd,
    hlo, hhi, ha, hb, ↓reduceIte, true_and]
  exact ⟨loc_mono (by decide), loc_mono (by decide), loc_mono (by decide),
    (loc_injective hd).ne (by decide), (loc_injective hd).ne (by decide)⟩

theorem via_mem (hd : d ∈ paths n r) (j : Step) : via j d ∈ edges n r := by
  obtain ⟨hl,hu,hs,_⟩ := step_spec j
  simp only [via, mem_edges, loc_card hd, hl, hu, ↓reduceIte, true_and]
  exact loc_mono hs

theorem ok_iff {S : Finset (Cube n)} {T : Finset Slot} :
    ok T S d ↔ ∀ t ∈ T, loc d t ∈ S := by
  simp [ok,query]

theorem query_card (hd : d ∈ paths n r) (T : Finset Slot) :
    (query T d).card = T.card := card_image_of_injective _ (loc_injective hd)

theorem ok_congr {S S' : Finset (Cube n)} {T : Finset Slot} {x : Cube n} {a : Slot}
    (hd : d ∈ paths n r) (he : loc d a = x)
    (h : ∀ v ∈ ball x 7, v ∈ S ↔ v ∈ S') : ok T S d ↔ ok T S' d := by
  subst x
  rw [ok_iff, ok_iff]
  exact forall_congr' fun t => forall_congr' fun _ => h _ (loc_ball hd a t)

theorem goodAt_congr {p q : ℝ} {S T : Finset (Cube n)} {x : Cube n}
    (h : ∀ v ∈ ball x 7, v ∈ S ↔ v ∈ T) :
    GoodAt r p q S x ↔ GoodAt r p q T x := by
  have he (z : Quad n) (hz : z ∈ quadsAt r x) :
      counted (bottomSet r z) inner S = counted (bottomSet r z) inner T := by
    unfold counted
    congr 2
    apply filter_congr
    intro c hc
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    apply ok_congr (a := 13) hc _ h
    exact (congrArg (fun q : Quad n => q.1.1) hc').trans (mem_filter.mp hz).2.2
  have hv (w : Edge n) (hw : w ∈ carriersAt r x) (j : Step) (b : Fin 3) :
      counted (topSet r w j) (other j b) S = counted (topSet r w j) (other j b) T := by
    unfold counted
    congr 2
    apply filter_congr
    intro c hc
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    apply ok_congr (a := lo j) hc _ h
    exact (congrArg Prod.fst hc').trans (mem_filter.mp hw).2
  unfold GoodAt
  apply and_congr
  · exact forall_congr' fun z => forall_congr' fun hz => by unfold Bottom; rw [he z hz]
  · exact forall_congr' fun w => forall_congr' fun hw =>
      forall_congr' fun j => forall_congr' fun b => by unfold Top; rw [hv w hw j b]

/-- Knowing the letters and any one vertex recovers the whole route. -/
theorem path_ext {a : Slot} (h : d ∈ paths n r) (h' : d' ∈ paths n r)
    (ha : loc d a = loc d' a) (hl : ∀ i, d.2 i = d'.2 i) : d = d' := by
  have e : d.2 = d'.2 := Function.Embedding.ext hl
  refine Prod.ext ?_ e
  rw [← union_sdiff_cancel_right (disjoint_mask h a),
      ← union_sdiff_cancel_right (disjoint_mask h' a)]
  change loc d a \ _ = loc d' a \ _
  rw [ha, e]

theorem coord_ext {s t : Slot} {i : Letter} (h : d ∈ paths n r) (h' : d' ∈ paths n r)
    (hs : loc d s = loc d' s) (ht : loc d t = loc d' t)
    (he : mask s ∆ mask t = {i}) : d.2 i = d'.2 i := by
  have e := loc_diff h s t
  rw [hs, ht, loc_diff h', he, map_singleton, map_singleton, singleton_inj] at e
  exact e.symm

theorem bottom_inj (hd : d ∈ bottomSet r z) (hd' : d' ∈ bottomSet r z)
    (he : ∀ i ∈ spare, d.2 i = d'.2 i) : d = d' := by
  obtain ⟨h,e⟩ := mem_filter.mp hd
  obtain ⟨h',e'⟩ := mem_filter.mp hd'
  have eq := e.trans e'.symm
  simp only [ends, Prod.mk.injEq] at eq
  obtain ⟨⟨hx,hy⟩,ha,hb⟩ := eq
  have c₄ : d.2 4 = d'.2 4 := coord_ext h h' hy hb (by decide)
  have c₅ : d.2 5 = d'.2 5 := coord_ext h h' hx hy (by decide)
  have c₆ : d.2 6 = d'.2 6 := coord_ext h h' hx ha (by decide)
  apply path_ext h h' hx
  intro i
  have hc : ∀ l : Letter, l ∈ spare ∨ l = 4 ∨ l = 5 ∨ l = 6 := by decide
  rcases hc i with hm|rfl|rfl|rfl
  · exact he _ hm
  · exact c₄
  · exact c₅
  · exact c₆

theorem top_inj (hd : d ∈ topSet r w j) (hd' : d' ∈ topSet r w j)
    (he : ∀ i ∈ free j, d.2 i = d'.2 i) : d = d' := by
  obtain ⟨h,e⟩ := mem_filter.mp hd
  obtain ⟨h',e'⟩ := mem_filter.mp hd'
  have eq := e.trans e'.symm
  simp only [via, Prod.mk.injEq] at eq
  apply path_ext h h' eq.1
  intro i
  by_cases hi : i = fixed j
  · subst i
    exact coord_ext h h' eq.1 eq.2 (step_spec j).2.2.2.1
  · exact he i (by simp [free,hi])

end
end Furedi.Det
