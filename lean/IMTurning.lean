import IMReady

/-! Identify the running extrema of the translated cumulative walk.
Before the low turn the prefix minimum is attained at the current
index. From the low turn on it remains fixed. The two maxima are
handled on the opposite sides of the high turn. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

namespace Walk
variable (B : Base n m q h X long)

include B in
lemma cast (i : ℕ) :
    (translated n q h X long i:ℤ) = psi n q h X long i + (W n:ℤ) := by
  rcases Nat.eq_zero_or_pos i with rfl|v
  · simp [translated,B.psi_zero]
  have p : n.choose (q-1) ≤ W n := Nat.choose_le_middle _ _
  have u : pairBefore n q h X (i+1-2*long.toNat) ≤ mainBefore n q h (i+1-2*long.toNat) := by
    rw [← B.pair_sum,← B.picked_sum]
    exact sum_le_sum (fun _ _ => B.pair_le _)
  rw [translated,Int.toNat_of_nonneg]
  rw [B.psi_formula v]
  omega

variable {B} (T : Turns B.book a b)

include B in
lemma at_index (i : ℕ) :
    psi n q h X long i = (before B.book.rawCols (i+1):ℤ) - before B.book.rawRows (i+1) := by
  simpa using B.psi_prefix (i+1)

include T

lemma left (e : i ≤ j) (u : j ≤ a) :
    translated n q h X long j ≤ translated n q h X long i := by
  have x := before_mono B.book.rawRows (show i+1 ≤ j+1 by omega)
  have l := at_index (B:=B) i
  have r := at_index (B:=B) j
  rw [T.low_empty (by omega)] at l r
  have := cast B i
  have := cast B j
  omega

lemma middle (v : a ≤ i) (e : i ≤ j) (u : j ≤ b) :
    translated n q h X long i ≤ translated n q h X long j := by
  have x := before_mono B.book.rawCols (show i+1 ≤ j+1 by omega)
  have l := at_index (B:=B) i
  have r := at_index (B:=B) j
  rw [T.stable_rows (by omega) (by omega)] at l
  rw [T.stable_rows (by omega) (by omega)] at r
  have := cast B i
  have := cast B j
  omega

lemma right (v : b ≤ i) (e : i ≤ j) :
    translated n q h X long j ≤ translated n q h X long i := by
  have x := before_mono B.book.rawRows (show i+1 ≤ j+1 by omega)
  have l := at_index (B:=B) i
  have r := at_index (B:=B) j
  rw [T.stable_cols (by omega)] at l
  rw [T.stable_cols (by omega)] at r
  have := cast B i
  have := cast B j
  omega

lemma at_left (i0 : i ≤ a) : translated n q h X long i ≤ W n := by
  have e := left T (Nat.zero_le _) i0
  simpa [translated,B.psi_zero] using e

lemma at_right (i0 : b ≤ i) : W n ≤ translated n q h X long i := by
  have e := right T i0 (le_max_left i (h+1))
  have := cast B (max i (h+1))
  have z := B.psi_end (le_max_right i (h+1))
  omega

lemma minimum (i : ℕ) :
    translated n q h X long a ≤ translated n q h X long i := by
  rcases le_total i a with e|e
  · exact left T e le_rfl
  rcases le_total i b with f|f
  · exact middle T le_rfl e f
  exact (at_left T le_rfl).trans (at_right T f)

lemma maximum (i : ℕ) :
    translated n q h X long i ≤ translated n q h X long b := by
  rcases le_total i a with e|e
  · exact (at_left T e).trans (at_right T le_rfl)
  rcases le_total i b with f|f
  · exact middle T e f le_rfl
  exact right T le_rfl f

lemma min_step (i : ℕ) :
    min (translated n q h X long (min i a)) (translated n q h X long (i+1)) =
      translated n q h X long (min (i+1) a) := by
  rcases lt_or_ge i a with p|p
  · rw [min_eq_left p.le,min_eq_left (show i+1≤a by omega),min_eq_right (left T (by omega) p)]
  rw [min_eq_right p,min_eq_right (show a ≤ i+1 by omega),min_eq_left (minimum T _)]

lemma max_step (l : a ≤ i) :
    max (translated n q h X long (min i b)) (translated n q h X long (i+1)) =
      translated n q h X long (min (i+1) b) := by
  rcases lt_or_ge i b with p|p
  · rw [min_eq_left p.le,min_eq_left (show i+1≤b by omega),max_eq_right (middle T l (by omega) p)]
  rw [min_eq_right p,min_eq_right (show b ≤ i+1 by omega),max_eq_left (maximum T _)]

lemma back_step (i : ℕ) :
    max (translated n q h X long (max (i+1) b)) (translated n q h X long i) =
      translated n q h X long (max i b) := by
  rcases lt_or_ge i b with p|p
  · rw [max_eq_right (show i+1≤b by omega),max_eq_right p.le,max_eq_left (maximum T _)]
  rw [max_eq_left (show b ≤ i+1 by omega),max_eq_left p,max_eq_right (right T p (by omega))]

end Walk

end Furedi.Outer.Design.Middle
