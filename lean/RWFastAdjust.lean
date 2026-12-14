import RWBandDigits

/-!
# Packed reservation adjustments

There is one receiving row, one donor target column, an array of
possible donor rows and an array of receiver target columns. The two
arrays are shared between point queries and prefix queries.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 1000000

structure AdjustTable where
  receiving : BandDigits
  donating : BandDigits
  rare : Band

namespace AdjustTable

def build (h nlo nhi : ℕ) : AdjustTable :=
  let Y := Reserve.middle h
  ⟨BandDigits.pack h (fun d => Y.I+d) (receiverBand h nlo nhi),
    BandDigits.pack h (fun d => Y.J+Y.C d) (donorBand h nlo nhi),
    rareBand h nlo nhi⟩

def valid (T : AdjustTable) := T.receiving.valid && T.donating.valid

def point (T : AdjustTable) (h j : ℕ) : Adjust :=
  let Y := Reserve.middle h
  ⟨select (Y.I == j) T.receiving.all,
    T.donating.point j + select (Y.K₀ == j) T.rare,
    T.receiving.point j + (select (Y.J == j) T.donating.all + select (Y.J == j) T.rare)⟩

def prior (T : AdjustTable) (h j : ℕ) : Adjust :=
  let Y := Reserve.middle h
  ⟨select (decide (Y.I < j)) T.receiving.all,
    T.donating.prior j + select (decide (Y.K₀ < j)) T.rare,
    T.receiving.prior j +
      (select (decide (Y.J < j)) T.donating.all + select (decide (Y.J < j)) T.rare)⟩

variable {h nlo nhi : ℕ}

lemma point_eq (v : (build h nlo nhi).valid) (j : ℕ) :
    (build h nlo nhi).point h j = adjust h nlo nhi j := by
  simp only [valid,build,Bool.and_eq_true] at v
  simp only [point,build,BandDigits.select_all,BandDigits.point_eq v.1,BandDigits.point_eq v.2]
  rfl

lemma prior_eq (v : (build h nlo nhi).valid) (j : ℕ) :
    (build h nlo nhi).prior h j = adjustSum h nlo nhi j := by
  simp only [valid,build,Bool.and_eq_true] at v
  simp only [prior,build,BandDigits.select_all,BandDigits.prior_eq v.1,BandDigits.prior_eq v.2]
  rfl

end AdjustTable

def fastAdjust (h nlo nhi j : ℕ) :=
  let T := AdjustTable.build h nlo nhi
  if T.valid then T.point h j else adjust h nlo nhi j

def fastAdjustSum (h nlo nhi j : ℕ) :=
  let T := AdjustTable.build h nlo nhi
  if T.valid then T.prior h j else adjustSum h nlo nhi j

theorem fastAdjust_eq (h nlo nhi j : ℕ) :
    fastAdjust h nlo nhi j = adjust h nlo nhi j := by
  simp only [fastAdjust]
  split
  · exact AdjustTable.point_eq (by assumption) _
  rfl

theorem fastAdjustSum_eq (h nlo nhi j : ℕ) :
    fastAdjustSum h nlo nhi j = adjustSum h nlo nhi j := by
  simp only [fastAdjustSum]
  split
  · exact AdjustTable.prior_eq (by assumption) _
  rfl

end Furedi.Outer.Design.Middle
