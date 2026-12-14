import RWWindows
import RWHigher

/-!
# End-to-end numerical assembly for the higher-dimensional ranges

The input consists of rods, a tile census, cumulative integer volume
orders with numerical depth windows, and periodic reserves. The raw
packing, representatives, regrouping tasks and coverage proofs are
all constructed from these data.
-/
namespace Furedi.Outer.Rewire
open Finset BooleanExtensions FiniteTable
open scoped Classical
noncomputable section

variable {R U : Type} {b : R → ℕ} {q n m h B : ℕ} {long : Bool}
    [Fintype R] [Fintype U] {P : Plan b q U long}

lemma inventory_card (I : Inventory n q b) : Fintype.card R = n.choose q := by
  have he := I.count q le_rfl
  unfold Live at he
  rw [Fintype.card_subtype] at he
  have he' : univ.filter (fun i => b i ≤ q) = (univ : Finset R) := by
    ext i
    simp [I.born i]
  rwa [he',card_univ] at he

private lemma empty_hits_zero (w : Tile) (long : Bool) (he : w.len long = 0) :
    w.left = 0 := by
  cases w <;> simp only [Tile.len,Tile.left] at * <;> omega

namespace Plan.Input
variable (A : P.Input n m h)

/-- Every main tile uses one zero, and every empty slot uses at least
one additional zero. Thus the extra zero count pays for all virtual
slots. -/
lemma hollow_bound :
    Fintype.card (Hollow A.sweep.cuts) + Fintype.card R ≤ n.choose (q+1) := by
  have he (j : R ⊕ U) :
      (if A.sweep.cuts.len j = 0 then 1 else 0) +
        (if j.isLeft then 1 else 0) ≤ (P.tile j).hits 0 := by
    rw [A.lengths]
    cases j with
    | inl i =>
      rw [if_neg (Nat.ne_of_gt (P.positive i))]
      simp [Tile.hits,P.zero]
    | inr a =>
      by_cases hz : (P.tile (.inr a)).len long = 0
      · simp [Tile.hits,hz,empty_hits_zero _ _ hz]
      simp [hz]
  have hs := sum_le_sum (s := univ) (fun j _ => he j)
  have hz : (∑ j : R ⊕ U, if j.isLeft then 1 else 0 : ℕ) = Fintype.card R := by
    rw [Fintype.sum_sum_type]
    simp
  unfold Hollow
  rw [Fintype.card_subtype]
  rw [sum_add_distrib,hz,sum_boole,Nat.cast_id,A.census.counts 0 A.params.depth] at hs
  exact hs

lemma virtual_room : Fintype.card (Hollow A.sweep.cuts) ≤ n.choose (q-5) := by
  have := A.hollow_bound
  rw [inventory_card A.inventory] at this
  have := A.space
  omega

/-- The two types of cycles are needed only where the corresponding
groups are nonempty. They may share their underlying demand slots. -/
structure Reserves (A : P.Input n m h) (B : ℕ) : Prop where
  dim : 3000 ≤ n
  zone : 44*n ≤ 100*(m-3*h-8)
  enough : 2*W n ≤ B*n^2
  splits : A.sweep.SplitReserve B
  tails : A.sweep.TailReserve B

namespace Reserves
variable {A} (Y : A.Reserves B)

def ready : A.sweep.Ready n h B where
  packed := A.raw_packed
  dim := Y.dim
  upper := by have := A.params.odd; have := A.params.cut; omega
  zone := by have := A.params.cut; have := Y.zone; have := Y.dim; omega
  enough := Y.enough
  profile := A.profile
  cycles := Y.splits
  localCycles := Y.tails

include Y

theorem central (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  obtain ⟨virt⟩ := Palette.virtual_space A.inventory A.virtual_room
  have t := A.palette.tickets virt A.params A.inventory A.packed A.census.counts
  exact Y.ready.central t (A.palette.valid virt) π hπ

theorem minimum : BalancedMin n := by
  obtain ⟨virt⟩ := Palette.virtual_space A.inventory A.virtual_room
  have t := A.palette.tickets virt A.params A.inventory A.packed A.census.counts
  exact Y.ready.minimum t (A.palette.valid virt)

end Reserves
end Plan.Input
end
end Furedi.Outer.Rewire
