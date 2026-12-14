import RWTrace
import RWRanks
import OXInput

/-!
# The integer sweep satisfies the geometric jump tests

For each nonempty group take its minimum high rank minus five.
The gap inequalities refer to all pairs of indices in a group. The
reserve multiplicity B is arbitrary subject to the displayed lower bound.
-/
namespace Furedi.Outer.Rewire
open Finset ExactFlow
open scoped Classical
noncomputable section

variable {R J S K : Type} {b : R → ℕ} {q h n B : ℕ}

lemma jump_of_gap [Fintype K] (lo hi : K ↪ Site b q)
    (hn : 3000 ≤ n) (hq : 2*q ≤ n)
    (hz : 44*n + 100*(2*h+5) ≤ 100*q)
    (hs : 2*W n ≤ Fintype.card K * n^2)
    (high : ∀ i, q ≤ (hi i).rank + 2*h)
    (gap : ∀ i k, (lo i).rank + 9 ≤ (hi k).rank) :
    Jump n lo hi := by
  have hp : 0 < Fintype.card K := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at hs
    have := width_pos n
    omega
  have hu : (univ : Finset K).Nonempty := univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hp)
  obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => (hi i).rank) hu
  have h₁ := high k
  have h₂ := (hi k).upper
  refine ⟨by omega,(hi k).rank - 5,by omega,Or.inl
    ⟨⟨hn,by omega,by omega⟩,?_,?_,hs⟩⟩
  · intro i
    have := gap i k
    omega
  intro i
  have hh : (hi k).rank ≤ (hi i).rank := hk i (mem_univ i)
  omega

namespace Sweep

variable [Fintype R] [Fintype J] [Fintype S] {D : Sweep b q J S}
    {G₁ G₂ : Type} {K₁ : G₁ → Type} {K₂ : G₂ → Type}
    [∀ g, Fintype (K₁ g)] [∀ g, Fintype (K₂ g)]

namespace Profile
variable (H : D.Profile h) (T : Wiring D.cuts G₁ K₁ G₂ K₂)
include H

omit [∀ g, Fintype (K₂ g)] in
lemma jump₁ (hn : 3000 ≤ n) (hq : 2*q ≤ n)
    (hz : 44*n + 100*(2*h+5) ≤ 100*q)
    (g : G₁) (hs : 2*W n ≤ Fintype.card (K₁ g) * n^2) :
    Jump n (T.low₁ g) (T.high₁ g) := by
  apply jump_of_gap _ _ hn hq hz hs
  · intro i
    rw [Wiring.high₁_apply]
    have hh := H.split_high (T.splits.live g i)
    have he := Run.last_rank _ (Cuts.split_front (T.splits.live g i))
    omega
  intro i k
  rw [Wiring.low₁_apply,Wiring.high₁_apply]
  have hg := H.split_gap (T.splits.live g i) (T.splits.live g k) (T.splits.aligned g i k)
  have hl := Run.first_rank (D.cuts.back (T.splits.slot g i)) (T.splits.live g i)
  have hh := Run.last_rank _ (Cuts.split_front (T.splits.live g k))
  omega

omit [∀ g, Fintype (K₁ g)] in
lemma jump₂ (hn : 3000 ≤ n) (hq : 2*q ≤ n)
    (hz : 44*n + 100*(2*h+5) ≤ 100*q)
    (g : G₂) (hs : 2*W n ≤ Fintype.card (K₂ g) * n^2) :
    Jump n (T.low₂ g) (T.high₂ g) := by
  apply jump_of_gap _ _ hn hq hz hs
  · intro i
    rw [Wiring.high₂_apply]
    have hh := H.tail_high (T.tails.live g i)
    have he := Run.last_rank _ (T.tails.live g i).1
    omega
  intro i k
  rw [Wiring.low₂_apply,Wiring.high₂_apply]
  have hg := H.tail_gap (T.tails.live g i) (T.tails.live g k)
  have hl := Run.first_rank _ (T.tails.live g i).2
  have hh := Run.last_rank _ (T.tails.live g k).1
  omega

end Profile

/-- A numerical certificate for the two jump lists. -/
structure Ready (D : Sweep b q J S) (n h B : ℕ) where
  packed : (Cuts.simple D.raw).Packed
  dim : 3000 ≤ n
  upper : 2*q ≤ n
  zone : 44*n + 100*(2*h+5) ≤ 100*q
  enough : 2*W n ≤ B*n^2
  profile : D.Profile h
  cycles : D.SplitReserve B
  localCycles : D.TailReserve B

namespace Ready
variable (H : D.Ready n h B)

def wiring : Wiring D.cuts D.cuts.SplitGroups D.cuts.SplitFiber D.cuts.TailGroups D.cuts.TailFiber :=
  D.cuts.canonical (of_raw H.packed)

lemma jump₁ (g : D.cuts.SplitGroups) : Jump n (H.wiring.low₁ g) (H.wiring.high₁ g) :=
  H.profile.jump₁ H.wiring H.dim H.upper H.zone g
    (H.enough.trans (Nat.mul_le_mul_right _ (H.cycles.copies.bound g)))

lemma jump₂ (g : D.cuts.TailGroups) : Jump n (H.wiring.low₂ g) (H.wiring.high₂ g) :=
  H.profile.jump₂ H.wiring H.dim H.upper H.zone g
    (H.enough.trans (Nat.mul_le_mul_right _ (H.localCycles.copies.bound g)))

include H in
lemma groups : Fintype.card D.cuts.SplitGroups + Fintype.card D.cuts.TailGroups ≤ n^3 := by
  have hd : ∀ j, D.cuts.demand j < h := fun j => (D.demand j).trans_lt (H.profile.small j)
  have ht := D.cuts.group_count hd
  rw [Fintype.card_sum] at ht
  have := H.dim
  have := H.upper
  have := H.zone
  have he : h ≤ n := by omega
  have hs := Nat.pow_le_pow_left he 2
  have hsq : n ≤ n^2 := by nlinarith
  have hcu : 2 * n^2 ≤ n^3 := by
    rw [pow_succ]
    exact (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (by omega))
  omega

end Ready
end Sweep
end
end Furedi.Outer.Rewire
