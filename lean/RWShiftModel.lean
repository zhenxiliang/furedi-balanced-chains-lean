import IMCounts

/-!
# Remove a repeated pool interval from the walk

The pool cancels inside each active cumulative branch before the
convex interpolation. This avoids treating two occurrences of the
same count as independent interval uncertainties. The discrepancy
from assigning the integer pairs remains at most one unit.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 1000000

variable {n m q h X L U i j : ℕ} {long : Bool} {A : Model h long}

namespace Model
variable (A : Model h long)

def shift (t : ℕ) :=
  let gap := Band.constant S - A.pool
  if t ≤ 2 then gap else gap.most (A.R (h-t))

def shiftWalk (i : ℕ) :=
  if i ≤ 1 then Band.constant S
  else if h+1 ≤ i then Band.constant S + A.R (h+i)
  else A.R (h+i) + (A.lambda.mix (A.shift i) (A.shift (i+1-2*long.toNat))).widen 1

end Model

namespace Context
variable (E : Context n m q h X L U long A)
include E

lemma shift (t : ℕ) :
    (A.shift t).Holds n (W n - n.choose (q-1) + mainBefore n q h t) := by
  have hg := (Band.whole n).sub E.pool
  simp only [Model.shift]
  split
  next he =>
    rw [E.base.before_zero he,Nat.add_zero]
    exact hg
  have hr := E.box.width (h-t) (by omega)
  rw [show m-(h-t) = q+min t h by have := E.sizing.cut; omega] at hr
  have hl : n.choose (q-1) ≤ W n := Nat.choose_le_middle _ _
  have hh : W n - n.choose (q-1) + mainBefore n q h t =
      max (W n - n.choose (q-1)) (n.choose (q+min t h)) := by
    unfold mainBefore
    omega
  rw [hh]
  exact hg.most hr

lemma shift_blend (i j : ℕ) :
    |((W n - n.choose (q-1) + (pairBefore n q h X i +
        (mainBefore n q h j - pairBefore n q h X j)) : ℕ):ℝ) -
      blend (share n q X) ((W n - n.choose (q-1) + mainBefore n q h i : ℕ):ℝ)
        ((W n - n.choose (q-1) + mainBefore n q h j : ℕ):ℝ)| ≤ 1 := by
  have he := E.blend_prefix i j
  rw [Nat.cast_add,Nat.cast_add (W n - _),Nat.cast_add (W n - _)]
  have z (a b c d r : ℝ) : a+b - blend r (a+c) (a+d) = b - blend r c d := by
    unfold blend
    ring
  rw [z]
  exact he

lemma shiftWalk (hi : i ≤ 3*h) :
    (A.shiftWalk i).Holds n (translated n q h X long i) := by
  by_cases he : i ≤ 1
  · simpa only [Model.shiftWalk,Model.walk,if_pos he] using E.walk hi
  by_cases ht : h+1 ≤ i
  · simpa only [Model.shiftWalk,Model.walk,if_neg he,if_pos ht] using E.walk hi
  rw [Model.shiftWalk,if_neg he,if_neg ht,E.walk_nat (by omega),
    Nat.add_comm (W n - n.choose (q-1)),Nat.add_assoc]
  exact (E.trailing hi).add ((E.lambda.mix_real (E.shift _) (E.shift _)).approx E.room
    (by rw [Nat.cast_one]; exact E.shift_blend _ _))

end Context
end Furedi.Outer.Design.Middle
