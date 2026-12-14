import RWGroups

/-!
# From low-to-high matchings to top-down splices

The split permutation is indexed by the owner of the front. The tail
permutation is indexed by the owner of the local head. The latter may
move a complete demand with a different internal split.
-/
namespace Furedi.Outer.Rewire
open scoped Classical
noncomputable section

variable {R J G₁ G₂ : Type} {K₁ : G₁ → Type} {K₂ : G₂ → Type}
    {b : R → ℕ} {q : ℕ} {C : Cuts b q J}

structure Route (C : Cuts b q J) (le : Site b q → Site b q → Prop) where
  μ : Equiv.Perm J
  ν : Equiv.Perm J
  backLen : ∀ j, (C.back (μ j)).len = (C.back j).len
  tailLen : ∀ j, C.demand (ν j) = C.demand j
  supplement : ∀ j, (C.head j).len = 0 → ν j = j
  edge₁ : ∀ j (hl : 0 < (C.back (μ j)).len) (hh : 0 < (C.front j).len),
    le ((C.back (μ j)).first hl) ((C.front j).last hh)
  edge₂ : ∀ j (hl : 0 < (C.front (ν j)).len) (hh : 0 < (C.head j).len),
    le ((C.front (ν j)).first hl) ((C.head j).last hh)

lemma Run.first_congr {j k : J} (s : J → Run b q)
    (e : j = k) (hj : 0 < (s j).len) (hk : 0 < (s k).len) :
    (s j).first hj = (s k).first hk := by subst k; rfl

namespace Wiring

variable [Fintype J] [Fintype R] (W : Wiring C G₁ K₁ G₂ K₂)
    (le : Site b q → Site b q → Prop)
    (σ : ∀ g, Equiv.Perm (K₁ g)) (ρ : ∀ g, Equiv.Perm (K₂ g))

def route
    (e₁ : ∀ g i, le (W.low₁ g i) (W.high₁ g (σ g i)))
    (e₂ : ∀ g i, le (W.low₂ g i) (W.high₂ g (ρ g i))) : Route C le where
  μ := W.splits.route σ
  ν := W.tails.route ρ
  backLen j := congrArg Prod.snd (W.splits.route_key σ j)
  tailLen j := congrArg Prod.fst (W.tails.route_key ρ j)
  supplement j h := W.tails.route_fixed ρ (by
    intro hj
    exact (Nat.ne_of_gt hj.1) h)
  edge₁ := by
    intro j hl hh
    have hs : C.split j := by
      unfold Cuts.split
      rwa [← show (C.back (W.splits.route σ j)).len = (C.back j).len from
        congrArg Prod.snd (W.splits.route_key σ j)]
    obtain ⟨⟨g,i⟩,rfl⟩ := (W.splits.cover j).mpr hs
    have edge := e₁ g ((σ g).symm i)
    rw [Equiv.apply_symm_apply] at edge
    have r := W.splits.route_slot σ g i
    rw [low₁_apply,high₁_apply] at edge
    rw [Run.first_congr C.back r.symm _ hl] at edge
    exact edge
  edge₂ := by
    intro j hl hh
    have ha : C.attach j := by
      refine ⟨hh,Cuts.front_pos ?_⟩
      rw [← show C.demand (W.tails.route ρ j) = C.demand j from
        congrArg Prod.fst (W.tails.route_key ρ j)]
      exact Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _)
    obtain ⟨⟨g,i⟩,rfl⟩ := (W.tails.cover j).mpr ha
    have edge := e₂ g ((ρ g).symm i)
    rw [Equiv.apply_symm_apply] at edge
    have r := W.tails.route_slot ρ g i
    rw [low₂_apply,high₂_apply] at edge
    rw [Run.first_congr C.front r.symm _ hl] at edge
    exact edge

lemma routed
    (e₁ : ∀ g, ∃ σ : Equiv.Perm (K₁ g), ∀ i, le (W.low₁ g i) (W.high₁ g (σ i)))
    (e₂ : ∀ g, ∃ ρ : Equiv.Perm (K₂ g), ∀ i, le (W.low₂ g i) (W.high₂ g (ρ i))) :
    Nonempty (Route C le) := by
  choose σ hs using e₁
  choose ρ hr using e₂
  exact ⟨W.route le σ ρ hs hr⟩

end Wiring
end
end Furedi.Outer.Rewire
