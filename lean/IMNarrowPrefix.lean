import IMBrackets

/-! Exact translated prefix formulae on the local brackets. The high
column formula cancels the shared trough once the first turn is past. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}
namespace Frame
variable {A : Model h long} (F : Frame n m q h X L U long A a b) {c : Bracket}
    (hc : Encloses h a b c) {V : ℕ → Adjust} (v : F.Adjusted V)
include F

lemma firstEmpty (hk : k ≤ a+1) : before ((Reserve.middle h).cols F.base.book) k = 0 := by
  have e := F.sorted.paid.col_prefix k
  rw [F.sorted.cuts.low_empty hk] at e
  omega

lemma lastFull (hk : b+1 ≤ k) :
    before ((Reserve.middle h).cols F.base.book) k =
      before ((Reserve.middle h).cols F.base.book) (h+2) := by
  have e (j : ℕ) (hj : b+1 ≤ j) : before ((Reserve.middle h).cols F.base.book) j =
      before ((Reserve.middle h).cols F.base.book) (b+1) := by
    apply before_flat _ hj
    intro i hi _
    by_contra! h
    have := F.sorted.cols_active (Nat.pos_of_ne_zero h)
    omega
  exact (e k hk).trans (e _ (by have := F.last;omega)).symm

include hc v

lemma lowN (hk : k ≤ 3*h+1) :
    (A.lowN c V k).Holds n (before F.sorted.axes.lowRod k) := by
  have e := F.sorted.low_prefix k
  have u := Walk.cast F.base (min (k-1) a)
  rw [← F.low_adj] at e
  rw [show before F.sorted.axes.lowRod k =
    W n - translated n q h X long (min (k-1) a) - before (lowAt F.base.book) k by omega]
  exact ((Band.whole n).sub (F.floorAt hc (by omega))).sub (v k hk).1

lemma highN (hk : k ≤ 3*h+1) :
    (A.highN c V k).Holds n (before F.sorted.axes.highRod k) := by
  rw [Model.highN]
  split
  · have z : before F.sorted.axes.highRod k = 0 := by
      change before (fun i => if b < i then (Reserve.middle h).rows F.base.book i else 0) k = 0
      rw [before_high,min_eq_left (by have := hc.high;omega),Nat.sub_self]
    rw [z]
    exact Band.zero _
  have e := F.sorted.high_prefix k
  have u := Walk.cast F.base (max (k-1) b)
  have w := Walk.cast F.base b
  have z := F.high_adj k
  have f := before_mono ((Reserve.middle h).reservedRows F.base.book) (min_le_left k (b+1))
  rw [show before F.sorted.axes.highRod k =
    translated n q h X long b - translated n q h X long (max (k-1) b) -
      before (highAt F.base.book) k by omega]
  exact ((F.local_max hc).sub (F.backAt hc (by omega))).sub (v k hk).2.1

lemma lowPopulation : (A.lowPopulation c V).Holds n (before F.sorted.axes.lowRod (q+2)) := by
  have e := F.lowN hc v (k:=3*h+1) le_rfl
  have z : F.sorted.axes.lowRod = (fun i =>
      if i ≤ a then (Reserve.middle h).rows F.base.book i else 0) := rfl
  have := F.above
  have := F.wide
  rw [z,before_low,min_eq_right (by omega)] at e
  rw [z,before_low,min_eq_right (by omega)]
  exact e

lemma highPopulation : (A.highPopulation c V).Holds n (before F.sorted.axes.highRod (q+2)) := by
  have x := F.wide
  have y := F.tall
  have z := F.last
  have t := F.sorted.high_mass (by omega) (by omega)
  have vb := Walk.cast F.base b
  have u := F.high_adj (q+2)
  have d := before_mono ((Reserve.middle h).reservedRows F.base.book)
    (min_le_left (q+2) (b+1))
  rw [min_eq_right (by omega : b+1 ≤ q+2)] at u d
  have p : before (highAt F.base.book) (q+2) = before (highAt F.base.book) (3*h+1) := by
    apply before_pad _ (by omega)
    intro i hi
    exact high_at_zero _ y (by omega)
  rw [p] at u
  rw [show before F.sorted.axes.highRod (q+2) =
      translated n q h X long b - W n - before (highAt F.base.book) (3*h+1) by omega]
  exact ((F.local_max hc).sub (Band.whole n)).sub (v _ le_rfl).2.1

lemma net (hk : k ≤ 3*h+1) :
    (A.net c V k).Holds n (before ((Reserve.middle h).cols F.base.book) k) := by
  rw [Model.net]
  split
  · rw [F.firstEmpty (by have := hc.left;omega)]
    exact Band.zero _
  have e := F.base.goal_count F.sorted.cuts k
  have low := Walk.cast F.base (min (k-1) a)
  have high := Walk.cast F.base (min (k-1) b)
  have o := F.sorted.cuts.ordered
  have g : before F.base.book.rawCols k =
      translated n q h X long (min (k-1) b) - translated n q h X long (min (k-1) a) := by
    rcases le_total (k-1) a with l|l
    · rw [min_eq_left l,min_eq_left (l.trans o),Nat.sub_self]
      exact F.sorted.cuts.low_empty (by omega)
    rw [max_eq_right l,min_comm] at e
    rw [min_eq_right l] at low ⊢
    omega
  have d := F.sorted.paid.col_prefix k
  rw [← d] at g
  rw [show before ((Reserve.middle h).cols F.base.book) k =
      translated n q h X long (min (k-1) b) - translated n q h X long (min (k-1) a) -
        before ((Reserve.middle h).reservedCols F.base.book) k by omega]
  exact ((F.topAt hc (by omega)).sub (F.floorAt hc (by omega))).sub (v k hk).2.2

lemma adjustedHigh (hk : k ≤ 3*h+1) :
    (A.adjustedHigh c V k).Holds n (before F.sorted.axes.highGoal k) := by
  rw [Model.adjustedHigh,F.sorted.high_goal]
  split
  · have x := F.wide
    have t := F.above
    have l := F.sorted.low_mass (by omega)
    have u := F.low_adj (3*h+1)
    rw [min_eq_right (by omega)] at u
    have e := F.sorted.goal_prefix k
    rw [max_eq_right (by have := hc.low;omega),min_comm] at e
    have z := Walk.cast F.base (min (k-1) b)
    have g : before ((Reserve.middle h).cols F.base.book) k - before F.sorted.axes.lowRod (q+2) =
        translated n q h X long (min (k-1) b) + before (lowAt F.base.book) (3*h+1) -
          (W n + before ((Reserve.middle h).reservedCols F.base.book) k) := by omega
    rw [g]
    exact ((F.topAt hc (by omega)).add (v _ le_rfl).1).sub ((Band.whole n).add (v k hk).2.2)
  exact (F.net hc v hk).sub (F.lowPopulation hc v)

end Frame

end Furedi.Outer.Design.Middle
