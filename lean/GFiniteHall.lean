import GFinite

/-!
# Lifting a transportation table

The vertices of each colour form a single orbit under automorphisms of the
relation. On any nonempty block of the relation, the two degrees are thus
constant. Double counting proves normalized matching for that block.
Summing these inequalities against the table proves Hall on the vertices.
-/
open Finset
open scoped Classical
noncomputable section
namespace Furedi.Transport

variable {α β : Type} [Fintype α]

def SymmetricCells (c : α → ℕ) (r : α → α → Prop) : Prop :=
  ∀ x y, c x = c y → ∃ e : Equiv.Perm α, e x = y ∧
    (∀ z, c (e z) = c z) ∧ (∀ u v, r (e u) (e v) ↔ r u v)

def cell (c : α → ℕ) (S : Finset α) (i : ℕ) := S.filter fun x => c x = i

def degree (c : α → ℕ) (r : α → α → Prop) (x : α) (j : ℕ) :=
  ((cell c univ j).filter (r x)).card

def fraction (c : α → ℕ) (S : Finset α) (i : ℕ) : ℝ :=
  (cell c S i).card / (cell c univ i).card

variable {c : α → ℕ} {r : α → α → Prop}

omit [Fintype α] in
lemma SymmetricCells.flip (h : SymmetricCells c r) : SymmetricCells c (fun x y => r y x) := by
  intro x y hxy
  obtain ⟨e,he,hc,hr⟩ := h x y hxy
  exact ⟨e,he,hc,fun u v => hr v u⟩

lemma SymmetricCells.total (h : SymmetricCells c r) (S : Finset α) (x : α) (j : ℕ) :
    (cell c S (c x)).card * degree c r x j =
      ∑ u ∈ cell c S (c x), ∑ v ∈ cell c univ j, if r u v then 1 else 0 := by
  symm
  apply sum_const_nat
  intro u hu
  obtain ⟨e,he,hc,hr⟩ := h u x (mem_filter.mp hu).2
  rw [← card_filter]
  apply card_equiv e
  intro z
  simp only [mem_filter,cell,hc,mem_univ]
  rw [← he,hr]

lemma SymmetricCells.bound (h : SymmetricCells c r) (S T : Finset α)
    (hclose : ∀ u ∈ S, ∀ v, r u v → v ∈ T) (x y : α) :
    (cell c S (c x)).card * degree c r x (c y) ≤
      (cell c T (c y)).card * degree c (fun u v => r v u) y (c x) := by
  rw [h.total,h.flip.total]
  let g (u v : α) : ℕ := if r u v then 1 else 0
  have eq (u) (hu : u ∈ cell c S (c x)) :
      ∑ v ∈ cell c univ (c y), g u v = ∑ v ∈ cell c T (c y), g u v := by
    symm
    apply sum_subset
    · exact filter_subset_filter _ (subset_univ _)
    · intro v hv hvt
      have hn : ¬r u v := fun huv =>
        hvt (mem_filter.mpr ⟨hclose u (mem_filter.mp hu).1 v huv,(mem_filter.mp hv).2⟩)
      exact if_neg hn
  change (∑ u ∈ cell c S (c x), ∑ v ∈ cell c univ (c y), g u v) ≤ _
  rw [sum_congr rfl eq,sum_comm]
  apply sum_le_sum
  intro v _
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
    (fun _ _ _ => Nat.zero_le _)

lemma SymmetricCells.normalized (h : SymmetricCells c r) (S T : Finset α)
    (hclose : ∀ u ∈ S, ∀ v, r u v → v ∈ T) {x y : α} (hxy : r x y) :
    fraction c S (c x) ≤ fraction c T (c y) := by
  have pos (z : α) : 0 < (cell c univ (c z)).card :=
    card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hd : 0 < degree c r x (c y) :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hxy⟩⟩
  have he := le_antisymm (h.bound univ univ (fun _ _ _ _ => mem_univ _) x y)
    (h.flip.bound univ univ (fun _ _ _ _ => mem_univ _) y x)
  unfold fraction
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (pos x)) (Nat.cast_pos.mpr (pos y))]
  norm_cast
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = ((cell c S (c x)).card * degree c r x (c y)) * (cell c univ (c y)).card := by
      rw [Nat.mul_right_comm]
    _ ≤ ((cell c T (c y)).card * degree c (fun u v => r v u) y (c x)) *
        (cell c univ (c y)).card := Nat.mul_le_mul_right _ (h.bound S T hclose x y)
    _ = _ := by rw [Nat.mul_right_comm, Nat.mul_assoc, ← he, Nat.mul_assoc]

def Marginal (c : α → ℕ) (A : Finset β) (f w : β → ℕ) : Prop :=
  ∀ i, (∑ a ∈ A.filter (fun a => f a = i), w a) = (cell c univ i).card

variable {A : Finset β} {f g w : β → ℕ}

lemma Marginal.sum_fraction (h : Marginal c A f w) (S : Finset α) :
    (∑ a ∈ A, (w a : ℝ) * fraction c S (f a)) = S.card := by
  let I := A.image f ∪ univ.image c
  have ha : ∀ a ∈ A, f a ∈ I := fun a h => mem_union_left _ (mem_image_of_mem f h)
  have hs : Set.MapsTo c ↑S ↑I := fun x _ => mem_union_right _ (mem_image_of_mem c (mem_univ _))
  rw [← sum_fiberwise_of_maps_to ha,card_eq_sum_card_fiberwise hs,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ a ∈ A.filter (fun a => f a = i), (w a : ℝ) * fraction c S i := by
      apply sum_congr rfl
      intro a ha'
      rw [(mem_filter.mp ha').2]
    _ = ((cell c S i).card : ℝ) := by
      rw [← sum_mul,← Nat.cast_sum,h i,fraction]
      by_cases hp : (cell c univ i).card = 0
      · have he : (cell c S i).card = 0 := Nat.eq_zero_of_le_zero
          ((card_le_card (show cell c S i ⊆ cell c univ i from
            filter_subset_filter _ (subset_univ _))).trans_eq hp)
        simp [hp,he]
      · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp)

/-- A table may repeat a cell pair. Its index type need not be the type of colours. -/
theorem lift (h : SymmetricCells c r) (hf : Marginal c A f w) (hg : Marginal c A g w)
    (edge : ∀ a ∈ A, ∃ x y, c x = f a ∧ c y = g a ∧ r x y) :
    ∃ e : Equiv.Perm α, ∀ x, r x (e x) := by
  let N (x : α) := univ.filter (r x)
  have hall (S : Finset α) : S.card ≤ (S.biUnion N).card := by
    let T := S.biUnion N
    have cl : ∀ u ∈ S, ∀ v, r u v → v ∈ T :=
      fun u hu v hrv => mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,hrv⟩⟩
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [← hf.sum_fraction, ← hg.sum_fraction]
    apply sum_le_sum
    intro a ha
    obtain ⟨x,y,hx,hy,hxy⟩ := edge a ha
    rw [← hx,← hy]
    exact mul_le_mul_of_nonneg_left (h.normalized S T cl hxy) (Nat.cast_nonneg _)
  obtain ⟨p,hp,hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hp,rfl⟩),
    fun x => (mem_filter.mp (hN x)).2⟩

end Furedi.Transport
