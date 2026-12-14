import XSTickets

/-! Assemble all short-dimension tickets from checked integer stocks.
Only the probabilistic cardinality test remains at this interface. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer
open FiniteTable Rewire

variable {n m q h u t k d K : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace Short

theorem from_rows [Fintype R] {p : R → Pattern}
    (z : Header n m q h K d long style) (I : Inventory n q b)
    (valid : ∀ i, (p i).valid h long style) (len : ∀ i, (p i).extent long = q+1-b i)
    (totals : ∀ t<h, (∑ i, (p i).hits t) + (if t=0 then d else 0) = demand n q t) :
    ValidSmall n m q := by
  let L := localRows valid len
  let G := L.grid
  have c (t) (ht : t<h) :
      (∑ j, (G.tile j).hits t) + (if t=0 then d else 0) = demand n q t := by
    rw [show (∑ j, (G.tile j).hits t) = _ from L.sum_hits t,totals t ht]
  have c0 : (∑ j, (G.tile j).hits 0) + d = n.choose (q+1) := by
    simpa only [demand,if_true] using c 0 (by have := z.types;omega)
  obtain ⟨P⟩ := free G I z.space c0 z.empty
  have vol : ∑ j, (P.runs j).len = ∑ i, (q+1-b i) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    have e : ∑ i : Fin d, (P.runs (.inr i)).len = 0 := sum_eq_zero (fun _ _ => rfl)
    rw [e,add_zero]
    apply sum_congr rfl
    intro i _
    exact ((p i).sum_tile (Tile.len long)).trans (len i)
  have packed := Cuts.simple_packed _ P.separate vol
  have T := P.tickets z I c
  exact .of_tickets T (Cuts.simple_flexible _ packed (P.valid I.born (fun _ => rfl)))

theorem Plan.valid {s : Stock} (H : Plan n m q h K d long style s) : ValidSmall n m q := by
  obtain ⟨p,hp,hl,hc⟩ := H.rows
  exact from_rows H.head (inventory H.head.mid) hp hl hc

theorem checked (n m q h K d : ℕ) (long style : Bool) (s : Stock)
    (ok : check n m q h K d long style s = true) : ValidSmall n m q :=
  (recover ok).valid

end Short

end Furedi.Outer
