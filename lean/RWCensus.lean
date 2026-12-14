import RWVolume

/-!
# Total exterior demand of a list of tiles

A short-fixed allocation has one bonus site per switch. A long-fixed
allocation has one bonus site per label less one per switch. The two
integer identities hold for an arbitrary placement of the tiles.
-/
namespace Furedi.Outer.Rewire
open Finset FiniteTable
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {n m q h X : ℕ} {R J : Type} {b : R → ℕ} {long : Bool}

def switches (w : Tile) : ℕ := if w.switch then 1 else 0

lemma tile_moment (w : Tile) (long : Bool) (hw : w.fits h) :
    w.len long + (if long then switches w else 0) =
      (∑ t ∈ range h, w.hits t * t) +
        (if long then ∑ t ∈ range h, w.hits t else switches w) := by
  obtain ⟨hl,hr⟩ := Tile.fits_iff.mp hw
  cases w <;> cases long <;>
    simp only [Tile.left,Tile.right] at hl hr <;>
    simp [Tile.len,Tile.hits,Tile.left,Tile.right,Tile.paired,Tile.switch,switches,
      add_mul,ite_mul,sum_add_distrib,sum_ite_eq,hl,hr]

variable [Fintype J] {tile : J → Tile}

structure Census (n q h : ℕ) (long : Bool) (tile : J → Tile) : Prop where
  fit : ∀ j, (tile j).fits h
  counts : ∀ t<h, ∑ j, (tile j).hits t = demand n q t
  switches_eq : (∑ j, switches (tile j)) + (if long then 2^(n-1) else h*W n) =
    (if long then (h+1)*W n else 2^(n-1))

namespace Census

lemma of_min (fit : ∀ j, (tile j).fits h)
    (counts : ∀ t<h, ∑ j, (tile j).hits t = demand n q t)
    (split : 2^(n-1) = h*W n + X) (hx : X ≤ W n)
    (mode : if long then W n ≤ 2*X else 2*X ≤ W n)
    (pairs : ∑ j, switches (tile j) = min X (W n-X)) :
    Census n q h long tile := by
  refine ⟨fit,counts,?_⟩
  rw [pairs]
  cases long <;> simp only [Bool.false_eq_true,if_false,if_true,add_mul,one_mul] at mode ⊢ <;> omega

variable (A : Census n q h long tile)
include A

lemma moment :
    (∑ j, ∑ t ∈ range h, (tile j).hits t * t) =
      ∑ t ∈ range h, demand n q t * t := by
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [← sum_mul,A.counts t (mem_range.mp ht)]

lemma labels (p : Params n m q h) :
    (∑ j, ∑ t ∈ range h, (tile j).hits t) = W n := by
  rw [sum_comm,sum_congr rfl (fun t ht => A.counts _ (mem_range.mp ht))]
  have hm : q+h = n/2 := by have := p.odd; have := p.cut; omega
  rw [type_total p.depth hm.le,hm,W]

lemma volume [Fintype R] (p : Params n m q h) (I : Inventory n q b) :
    ∑ j, (tile j).len long = ∑ i, (q+1-b i) := by
  have hv := out_moment p I
  have he := A.switches_eq
  have hm := A.moment
  have hl := A.labels p
  have ha := sum_congr (s₁ := univ) rfl (fun j _ => tile_moment _ long (A.fit j))
  cases long <;>
    simp only [Bool.false_eq_true,if_true,if_false,add_zero,sum_add_distrib,add_mul,one_mul] at he ha <;>
    omega

end Census
end
end Furedi.Outer.Rewire
