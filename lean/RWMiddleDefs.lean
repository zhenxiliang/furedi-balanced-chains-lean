import RWAdjustSound
import RWQuantile

/-!
# Axis data for an integer parameter leaf

Row and column coordinates are strictly preceding prefixes.
The row cap 3h+1 denotes the unbounded last class. In that case
only the upper length bound, never the lower bound, is replaced by q+1.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire

structure AxisTable where
  rows : ℕ → Band
  cols : ℕ → Band
  pop : Band
  rmax : ℕ
  cmax : ℕ
  cmin : ℕ

structure Processed where
  low : AxisTable
  high : AxisTable
  additions : ℕ → Band

structure AxisTable.Sound (T : AxisTable) (n q h : ℕ) (f g : ℕ → ℕ) : Prop where
  rows : ∀ k≤T.rmax, (T.rows k).Holds n (before f k)
  cols : ∀ k≤T.cmax, (T.cols k).Holds n (before g k)
  pop : T.pop.Holds n (before f (q+2))
  lower : before g T.cmin = 0
  colEnd : before g (T.cmax+1) = before g (h+2)
  rowEnd : T.rmax = 3*h+1 ∨ before f (T.rmax+1) = before f (q+2)

variable {n m q h : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {F : Flow (Reserve.middle h) A}

structure Processed.Sound (P : Processed) (Z : Axes F) : Prop where
  low : P.low.Sound n q h Z.lowRod Z.lowGoal
  high : P.high.Sound n q h Z.highRod Z.highGoal
  additions : ∀ d ∈ (Reserve.middle h).lengths, (P.additions d).Holds n (A.additions d)
  extras : ∀ d, (Reserve.middle h).d₁ < d → A.additions d = 0

end Furedi.Outer.Design.Middle
