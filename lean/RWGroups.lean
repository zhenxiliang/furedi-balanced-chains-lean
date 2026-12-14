import RWRuns

/-!
# Two lists of endpoint tasks

All four endpoint lists are computed from the initial cuts. Even a
singleton front, used in both rounds, has a predetermined position.
A matching maps low endpoints to high endpoints. To read words down
from their heads we use the inverse permutation within each group.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {R J G : Type} {K : G → Type} {b : R → ℕ} {q : ℕ} {C : Cuts b q J}
    {G₁ G₂ : Type} {K₁ : G₁ → Type} {K₂ : G₂ → Type}

namespace Groups
variable {active : J → Prop} {key : J → ℕ × ℕ}
    (D : Groups J G K active key)

def slot (g : G) (i : K g) : J := D.embed ⟨g,i⟩

lemma slot_inj (g : G) : Function.Injective (D.slot g) := by
  intro i k e
  have h := D.embed.injective (a₁ := ⟨g,i⟩) (a₂ := ⟨g,k⟩) e
  exact eq_of_heq (Sigma.mk.inj h).2

lemma live (g : G) (i : K g) : active (D.slot g i) :=
  (D.cover _).mp ⟨⟨g,i⟩,rfl⟩

/-- The marked point may be either end of the same part of every
segment in this group. No extra endpoint injectivity is assumed. -/
def mark [Fintype J] [Fintype R] (packed : C.Packed) (u : Part) (g : G)
    (f : K g → Site b q)
    (hf : ∀ i, f i ∈ (C.run (D.slot g i) u).word) : K g ↪ Site b q where
  toFun := f
  inj' i k e := D.slot_inj g (packed.common (hf i) (by rw [e]; exact hf k)
    (k := D.slot g k) (v := u)).1

def route (σ : ∀ g, Equiv.Perm (K g)) : Equiv.Perm J :=
  Equiv.Perm.extendDomain (Equiv.sigmaCongrRight (fun g => (σ g).symm))
    (Equiv.ofInjective D.embed D.embed.injective)

lemma route_slot (σ : ∀ g, Equiv.Perm (K g)) (g : G) (i : K g) :
    D.route σ (D.slot g i) = D.slot g ((σ g).symm i) :=
  Equiv.Perm.extendDomain_apply_image (Equiv.sigmaCongrRight (fun g => (σ g).symm))
    (Equiv.ofInjective D.embed D.embed.injective) ⟨g,i⟩

lemma route_fixed (σ : ∀ g, Equiv.Perm (K g)) {j : J} (h : ¬ active j) :
    D.route σ j = j :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ (mt (D.cover j).mp h)

lemma route_key (σ : ∀ g, Equiv.Perm (K g)) (j : J) : key (D.route σ j) = key j := by
  by_cases h : active j
  · obtain ⟨⟨g,i⟩,rfl⟩ := (D.cover j).mpr h
    rw [show D.embed ⟨g,i⟩ = D.slot g i from rfl,route_slot]
    exact D.aligned _ _ _
  rw [D.route_fixed _ h]

end Groups

namespace Wiring
variable [Fintype J] [Fintype R] (W : Wiring C G₁ K₁ G₂ K₂)

def low₁ (g : G₁) : K₁ g ↪ Site b q :=
  W.splits.mark W.packed .back g
    (fun i => (C.back (W.splits.slot g i)).first (W.splits.live g i))
    (fun _ => Run.mem_first _ _)

def high₁ (g : G₁) : K₁ g ↪ Site b q :=
  W.splits.mark W.packed .front g
    (fun i => (C.front (W.splits.slot g i)).last (Cuts.split_front (W.splits.live g i)))
    (fun _ => Run.mem_last _ _)

def low₂ (g : G₂) : K₂ g ↪ Site b q :=
  W.tails.mark W.packed .front g
    (fun i => (C.front (W.tails.slot g i)).first (W.tails.live g i).2)
    (fun _ => Run.mem_first _ _)

def high₂ (g : G₂) : K₂ g ↪ Site b q :=
  W.tails.mark W.packed .head g
    (fun i => (C.head (W.tails.slot g i)).last (W.tails.live g i).1)
    (fun _ => Run.mem_last _ _)

@[simp] lemma low₁_apply (g : G₁) (i : K₁ g) :
    W.low₁ g i = (C.back (W.splits.slot g i)).first (W.splits.live g i) := rfl

@[simp] lemma high₁_apply (g : G₁) (i : K₁ g) :
    W.high₁ g i = (C.front (W.splits.slot g i)).last (Cuts.split_front (W.splits.live g i)) := rfl

@[simp] lemma low₂_apply (g : G₂) (i : K₂ g) :
    W.low₂ g i = (C.front (W.tails.slot g i)).first (W.tails.live g i).2 := rfl

@[simp] lemma high₂_apply (g : G₂) (i : K₂ g) :
    W.high₂ g i = (C.head (W.tails.slot g i)).last (W.tails.live g i).1 := rfl

end Wiring
end
end Furedi.Outer.Rewire
