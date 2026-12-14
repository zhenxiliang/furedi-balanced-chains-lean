import RWGroups

/-!
# The actual nonempty groups

Use exactly one group for each nonempty key. The key of the first
round records both run lengths (equivalently the demand and front
length). The key of the second records the entire demand only.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {R J : Type} {b : R → ℕ} {q h B : ℕ} {C : Cuts b q J}
    [Fintype J]

namespace Groups

variable (active : J → Prop) (key : J → ℕ × ℕ)

def bins : Finset (ℕ × ℕ) := (univ.filter active).image key

abbrev Fiber (g : ↥(bins active key)) := {j // active j ∧ key j = g.val}

lemma witness (g : ↥(bins active key)) : ∃ j, active j ∧ key j = g.val := by
  simpa only [bins,mem_image,mem_filter,mem_univ,true_and] using g.property

def byKey : Groups J ↥(bins active key) (Fiber active key) active key where
  embed := {
    toFun := fun p => p.2.val
    inj' := by
      rintro ⟨g,⟨j,hj,r⟩⟩ ⟨g',⟨j',hj',r'⟩⟩ e
      change j = j' at e
      subst j'
      have he : g = g' := Subtype.ext (r.symm.trans r')
      subst g'
      rfl }
  cover j := by
    constructor
    · rintro ⟨⟨g,i⟩,rfl⟩
      exact i.property.1
    intro hj
    have h : key j ∈ bins active key := mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    exact ⟨⟨⟨key j,h⟩,⟨j,hj,rfl⟩⟩,rfl⟩
  aligned _ i k := i.property.2.trans k.property.2.symm

@[simp] lemma byKey_slot (g : ↥(bins active key)) (i : Fiber active key g) :
    (byKey active key).slot g i = i.val := rfl

/-- Copies supplied by the reserve may be only a subset of the group. -/
def Copies (B : ℕ) : Prop :=
  ∀ j, active j → ∃ f : Fin B ↪ J, ∀ i, active (f i) ∧ key (f i) = key j

variable {active key}

lemma Copies.bound (hc : Copies active key B) (g : ↥(bins active key)) :
    B ≤ Fintype.card (Fiber active key g) := by
  obtain ⟨j,hj,rfl'⟩ := witness active key g
  obtain ⟨f,hf⟩ := hc j hj
  let e : Fin B ↪ Fiber active key g :=
    ⟨fun i => ⟨f i,(hf i).1,(hf i).2.trans rfl'⟩,fun _ _ he => f.injective (congrArg Subtype.val he)⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e

lemma num_le (hbox : ∀ j, active j → (key j).1 < h ∧ (key j).2 < h) :
    Fintype.card ↥(bins active key) ≤ h^2 := by
  have sub : bins active key ⊆ (range h) ×ˢ range h := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr (by simpa only [mem_range] using hbox _ (mem_filter.mp hj).2)
  rw [Fintype.card_coe]
  simpa only [card_product,card_range,sq] using card_le_card sub

end Groups

namespace Cuts
variable (C : Cuts b q J)

abbrev SplitGroups := ↥(Groups.bins C.split C.splitKey)
abbrev TailGroups := ↥(Groups.bins C.attach C.attachKey)
abbrev SplitFiber := Groups.Fiber C.split C.splitKey
abbrev TailFiber := Groups.Fiber C.attach C.attachKey

def canonical [Fintype R] (packed : C.Packed) :
    Wiring C C.SplitGroups C.SplitFiber C.TailGroups C.TailFiber :=
  ⟨packed,Groups.byKey _ _,Groups.byKey _ _⟩

lemma split_count (bound : ∀ j, C.demand j < h) :
    Fintype.card C.SplitGroups ≤ h^2 := by
  apply Groups.num_le
  intro j _
  have := bound j
  simp only [splitKey] at *
  unfold demand at this
  omega

lemma tail_count (bound : ∀ j, C.demand j < h) :
    Fintype.card C.TailGroups ≤ h := by
  have sub : Groups.bins C.attach C.attachKey ⊆ (range h) ×ˢ ({0} : Finset ℕ) := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    simp [attachKey,bound j]
  rw [Fintype.card_coe]
  simpa only [card_product,card_range,card_singleton,mul_one] using card_le_card sub

lemma group_count (bound : ∀ j, C.demand j < h) :
    Fintype.card (C.SplitGroups ⊕ C.TailGroups) ≤ h^2 + h := by
  rw [Fintype.card_sum]
  exact Nat.add_le_add (C.split_count bound) (C.tail_count bound)

end Cuts
end
end Furedi.Outer.Rewire
