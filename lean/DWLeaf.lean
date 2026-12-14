import DWNumeric
import RWBand

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Middle
/-- An interval may enclose more than one central dimension. The auxiliary
width and first-difference arrays are normalized by the common scale S. -/
structure Bounds (n m h X : ℕ) (L U : ℕ) (R D : ℕ → Band) (p : Band) : Prop where
  low : L ≤ m+1
  high : m+1 ≤ U
  rem : p.Holds n X
  width : ∀ i ≤ 4*h, (R i).Holds n (n.choose (m-i))
  step : ∀ i ≤ 4*h, (D i).Holds n (layerGap n m i)
end Middle

end
end Furedi.Outer.Design
