import IMScan

/-! Removing the reserved classes from the ordinary ordering. Receivers
are below the middle cut and all periodic or dedicated donors are above
it. Therefore the two row adjustments separate exactly. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

namespace Model
variable (A : Model h long) (V : ℕ → Adjust)

def lowRows (k : ℕ) := A.lowRaw k - (V k).adjLow
def highRows (k : ℕ) := A.highRaw k - (V k).adjHigh
def lowPop := A.lowRows V (3*h+1)
def highPop := A.crest (3*h) - Band.constant S - (V (3*h+1)).adjHigh
def columns (k : ℕ) := A.goalRaw k - (V k).adjPos
def lowCols (k : ℕ) := (A.columns V k).least (A.lowPop V)
def highCols (k : ℕ) := A.columns V k - A.lowPop V

end Model

namespace Frame
variable {A : Model h long} (F : Frame n m q h X L U long A a b)

def Adjusted (V : ℕ → Adjust) : Prop :=
  ∀ k ≤ 3*h+1,
    (V k).adjLow.Holds n (before (lowAt F.base.book) k) ∧
    (V k).adjHigh.Holds n (before (highAt F.base.book) k) ∧
    (V k).adjPos.Holds n (before ((Reserve.middle h).reservedCols F.base.book) k)

lemma adjusted (dom : Domain n h i j) : F.Adjusted (adjustSum h i j) :=
  fun k _ => dom.adjustSum F.base.book k

include F

lemma low_piece (i : ℕ) :
    lowAt F.base.book i =
      if i ≤ a then (Reserve.middle h).reservedRows F.base.book i else 0 := by
  have e := low_add_high F.base.book i
  have x := F.above
  have y := F.below
  split
  · rw [high_at_zero _ F.tall (by omega),add_zero] at e
    exact e
  by_cases h0 : h/2 < i
  · exact low_at_zero _ h0
  have g := F.sorted.paid.row i
  rw [Book.rawRows,Nat.sub_eq_zero_of_le (F.sorted.cuts.middle _ (by omega) (by omega))] at g
  omega

lemma high_piece (i : ℕ) :
    highAt F.base.book i =
      if b < i then (Reserve.middle h).reservedRows F.base.book i else 0 := by
  have e := low_add_high F.base.book i
  have y := F.below
  split
  · rw [low_at_zero _ (by omega),zero_add] at e
    exact e
  exact high_at_zero _ F.tall (by have := F.last;omega)

lemma low_adj (k : ℕ) :
    before (lowAt F.base.book) k =
      before ((Reserve.middle h).reservedRows F.base.book) (min k (a+1)) := by
  rw [funext F.low_piece,before_low]

lemma high_adj (k : ℕ) :
    before (highAt F.base.book) k =
      before ((Reserve.middle h).reservedRows F.base.book) k -
      before ((Reserve.middle h).reservedRows F.base.book) (min k (b+1)) := by
  rw [funext F.high_piece,before_high]

variable {V : ℕ → Adjust} (v : F.Adjusted V)
include v

lemma lowRows (hk : k ≤ 3*h+1) :
    (A.lowRows V k).Holds n (before F.sorted.axes.lowRod k) := by
  have e := (F.lowRaw hk).sub (v k hk).1
  rw [F.low_adj] at e
  change (A.lowRows V k).Holds n
    (before (fun i => if i ≤ a then (Reserve.middle h).rows F.base.book i else 0) k)
  rw [before_low]
  have b := F.sorted.paid.row_prefix (min k (a+1))
  rwa [← b,Nat.add_sub_cancel] at e

lemma highRows (hk : k ≤ 3*h+1) :
    (A.highRows V k).Holds n (before F.sorted.axes.highRod k) := by
  have e := (F.highRaw hk).sub (v k hk).2.1
  rw [F.high_adj] at e
  change (A.highRows V k).Holds n
    (before (fun i => if b < i then (Reserve.middle h).rows F.base.book i else 0) k)
  rw [before_high]
  have c := F.sorted.paid.row_prefix (min k (b+1))
  have d := F.sorted.paid.row_prefix k
  have g := before_mono ((Reserve.middle h).reservedRows F.base.book) (min_le_left k (b+1))
  rw [← c,← d] at e
  exact e_of_eq (by omega) e
  where
    e_of_eq {x y : ℕ} {I : Band} (h : x = y) (e : I.Holds n x) : I.Holds n y := h ▸ e

lemma lowPop : (A.lowPop V).Holds n (before F.sorted.axes.lowRod (q+2)) := by
  have e := F.lowRows v (k:=3*h+1) le_rfl
  have s : F.sorted.axes.lowRod = (fun i =>
      if i ≤ a then (Reserve.middle h).rows F.base.book i else 0) := rfl
  have := F.above
  have := F.wide
  rw [s,before_low,min_eq_right (by omega)] at e
  rw [s,before_low,min_eq_right (by omega)]
  exact e

lemma highPop : (A.highPop V).Holds n (before F.sorted.axes.highRod (q+2)) := by
  have x := F.wide
  have y := F.tall
  have z := F.last
  have a := F.sorted.high_mass (by omega) (by omega)
  have vb := Walk.cast F.base b
  have c := F.high_adj (q+2)
  have d := before_mono ((Reserve.middle h).reservedRows F.base.book)
    (min_le_left (q+2) (b+1))
  rw [min_eq_right (by omega : b+1 ≤ q+2)] at c d
  have p : before (highAt F.base.book) (q+2) = before (highAt F.base.book) (3*h+1) := by
    apply before_pad _ (by omega)
    intro i hi
    exact high_at_zero _ y (by omega)
  rw [p] at c
  have e := (F.global_peak.sub (Band.whole n)).sub (v (3*h+1) le_rfl).2.1
  rw [show before F.sorted.axes.highRod (q+2) =
      translated n q h X long b - W n - before (highAt F.base.book) (3*h+1) by omega]
  exact e

lemma columns (hk : k ≤ 3*h+1) :
    (A.columns V k).Holds n (before ((Reserve.middle h).cols F.base.book) k) := by
  have e := (F.goalRaw hk).sub (v k hk).2.2
  rwa [← F.sorted.paid.col_prefix k,Nat.add_sub_cancel] at e

lemma lowCols (hk : k ≤ 3*h+1) :
    (A.lowCols V k).Holds n (before F.sorted.axes.lowGoal k) := by
  rw [F.sorted.low_goal]
  exact (F.columns v hk).least (F.lowPop v)

lemma highCols (hk : k ≤ 3*h+1) :
    (A.highCols V k).Holds n (before F.sorted.axes.highGoal k) := by
  rw [F.sorted.high_goal]
  exact (F.columns v hk).sub (F.lowPop v)

end Frame

end Furedi.Outer.Design.Middle
