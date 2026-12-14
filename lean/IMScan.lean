import IMTurning

/-! Three one-dimensional scans for the prefix tables.
The middle index is known to lie between both turning points. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

namespace Model
variable (A : Model h long)

def trough : ℕ → Band
  | 0 => A.walk 0
  | i+1 => (trough i).least (A.walk (i+1))

def crest : ℕ → Band
  | 0 => A.walk 0
  | i+1 => if i+1 ≤ h/2 then A.walk (i+1) else (crest i).most (A.walk (i+1))

def back : ℕ → Band
  | 0 => A.walk (3*h)
  | i+1 => (back i).most (A.walk (3*h-(i+1)))

def lowRaw (k : ℕ) := Band.constant S - A.trough (k-1)
def highRaw (k : ℕ) := A.crest (3*h) - A.back (3*h-(k-1))
def goalRaw (k : ℕ) := A.crest (k-1) - A.trough (k-1)

end Model

structure Frame (n m q h X L U : ℕ) (long : Bool) (A : Model h long) (a b : ℕ)
    extends Context n m q h X L U long A where
  above : a < h/2
  below : h/2 ≤ b
  last : b ≤ h+1
  sorted : Sorted (Reserve.middle h) base.book a b

namespace Frame
variable {A : Model h long} (F : Frame n m q h X L U long A a b)
include F

lemma tall : 40 ≤ h := F.sizing.height
lemma wide : 49*h ≤ q := F.sizing.width

lemma trough (hi : i ≤ 3*h) :
    (A.trough i).Holds n (translated n q h X long (min i a)) := by
  induction i with
  | zero =>
    rw [Model.trough,min_eq_left (Nat.zero_le a)]
    exact F.toContext.walk hi
  | succ i ih =>
    rw [Model.trough,← Walk.min_step F.sorted.cuts]
    exact (ih (by omega)).least (F.toContext.walk hi)

lemma crest (hi : i ≤ 3*h) :
    (A.crest i).Holds n (translated n q h X long (min i b)) := by
  induction i with
  | zero =>
    rw [Model.crest,min_eq_left (Nat.zero_le b)]
    exact F.toContext.walk hi
  | succ i ih =>
    rw [Model.crest]
    split
    · rw [min_eq_left (by have := F.below;omega)]
      exact F.toContext.walk hi
    rw [← Walk.max_step F.sorted.cuts (by have := F.above;omega)]
    exact (ih (by omega)).most (F.toContext.walk hi)

lemma back (hi : i ≤ 3*h) :
    (A.back i).Holds n (translated n q h X long (max (3*h-i) b)) := by
  induction i with
  | zero =>
    rw [Model.back,Nat.sub_zero,max_eq_left (by have := F.tall;have := F.last;omega)]
    exact F.toContext.walk le_rfl
  | succ i ih =>
    rw [Model.back,← Walk.back_step F.sorted.cuts,
      show 3*h-(i+1)+1=3*h-i by omega]
    exact (ih (by omega)).most (F.toContext.walk (Nat.sub_le _ _))

lemma global_peak :
    (A.crest (3*h)).Holds n (translated n q h X long b) := by
  have e := F.crest (i:=3*h) le_rfl
  rw [min_eq_right (by have := F.tall;have := F.last;omega)] at e
  exact e

lemma lowRaw (hk : k ≤ 3*h+1) :
    (A.lowRaw k).Holds n (before F.base.book.rawRows (min k (a+1))) := by
  have e := F.base.low_count F.sorted.cuts k
  have b := Walk.cast F.base (min (k-1) a)
  rw [Model.lowRaw,show before F.base.book.rawRows (min k (a+1)) =
    W n-translated n q h X long (min (k-1) a) by omega]
  exact (Band.whole n).sub (F.trough (by omega))

lemma highRaw (hk : k ≤ 3*h+1) :
    (A.highRaw k).Holds n (before F.base.book.rawRows k -
      before F.base.book.rawRows (min k (b+1))) := by
  have e := F.base.high_count F.sorted.cuts k
  have a := Walk.cast F.base (max (k-1) b)
  have u := Walk.cast F.base b
  have r := F.back (Nat.sub_le (3*h) (k-1))
  rw [show 3*h-(3*h-(k-1))=k-1 by omega] at r
  rw [show before F.base.book.rawRows k - before F.base.book.rawRows (min k (b+1)) =
      translated n q h X long b - translated n q h X long (max (k-1) b) by omega]
  exact F.global_peak.sub r

lemma goalRaw (hk : k ≤ 3*h+1) :
    (A.goalRaw k).Holds n (before F.base.book.rawCols k) := by
  have e := F.base.goal_count F.sorted.cuts k
  have c := Walk.cast F.base (min (k-1) b)
  have d := Walk.cast F.base (min (k-1) a)
  have o := F.sorted.cuts.ordered
  have g : before F.base.book.rawCols k =
      translated n q h X long (min (k-1) b) - translated n q h X long (min (k-1) a) := by
    rcases le_total (k-1) a with l|l
    · rw [min_eq_left l,min_eq_left (l.trans o),Nat.sub_self]
      exact F.sorted.cuts.low_empty (by omega)
    rw [max_eq_right l,min_comm] at e
    rw [min_eq_right l] at d ⊢
    omega
  rw [g]
  exact (F.crest (by omega)).sub (F.trough (by omega))

end Frame

end Furedi.Outer.Design.Middle
