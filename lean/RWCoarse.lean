import RWFast

/-!
# Small fixed-count grids for middle-height parameter leaves

Split the interval from zero through the upper population bound into
equal-width cells, with one extra cut at the lower population bound.
Four binary searches propose the box at each cell. Independent checks
of all endpoints validate the resulting table, even if the supplied
interval functions are not monotone.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire BooleanExtensions
set_option maxHeartbeats 1000000

namespace AxisTable

def seekLower (f : ℕ → Band) (x m : ℕ) :=
  bisect (fun i => decide (x < (f (i+1)).hi)) 16 0 m

def seekUpper (f : ℕ → Band) (y m : ℕ) :=
  bisect (fun i => decide (y ≤ (f (i+1)).lo)) 16 0 m

def interval (T : AxisTable) (x y : ℕ) : Cell :=
  ⟨x,y,seekLower T.rows x T.rmax,seekUpper T.rows y T.rmax,
   max T.cmin (seekLower T.cols x T.cmax),seekUpper T.cols y T.cmax⟩

def splitAtLower (T : AxisTable) (x y : ℕ) : List Cell :=
  if x < T.pop.lo && T.pop.lo < y then
    [T.interval x T.pop.lo,T.interval T.pop.lo y]
  else [T.interval x y]

def uniform (T : AxisTable) (count : ℕ) : List Cell :=
  (List.range count).flatMap (fun i =>
    T.splitAtLower (i*T.pop.hi/count) ((i+1)*T.pop.hi/count))

end AxisTable

def Processed.coarse (P : Processed) (a b : ℕ) : Tables :=
  ⟨P.low.uniform a,P.high.uniform b⟩

def Processed.quick (P : Processed) (h nlo nhi a b : ℕ) :=
  (P.coarse a b).fast P h nlo nhi

variable {n m q h nlo nhi X a b : ℕ} {P : Processed}
    {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {F : Flow (Reserve.middle h) A}
    {Z : Axes F}
namespace Processed.Sound
variable (C : P.Sound Z) (D : Domain n h nlo nhi) (s : Sizing n m q h X)

noncomputable def from_quick (ok : P.quick h nlo nhi a b) : F.Check :=
  C.checked D _ (Tables.fast_sound (T := P.coarse a b) ok)

include C D s

theorem quick_minimum (ok : P.quick h nlo nhi a b) : BalancedMin n :=
  s.from_matrix s.middle_setup (C.from_quick D ok)

theorem quick_central (ok : P.quick h nlo nhi a b)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  s.from_matrix_central s.middle_setup (C.from_quick D ok) π hπ

end Processed.Sound
end Furedi.Outer.Design.Middle
