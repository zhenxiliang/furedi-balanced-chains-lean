import RWParameters
import HGBasic

/-! Row and column margins after reserving the transfer cycles. -/
namespace Furedi.Outer.Design
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section

variable {n m q h : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]

namespace Reserve
variable (Y : Reserve h) (A : Book n m q h long M U)

def reservedRows (i : ℕ) :=
  ∑ d ∈ Y.lengths, ((if Y.I = i then Y.receivers n d else 0) +
    (if Y.donorLength n A.additions d = i then Y.donors n A.additions d else 0))

def reservedCols (l : ℕ) :=
  ∑ d ∈ Y.lengths, ((if Y.I+d = l then Y.receivers n d else 0) +
    (if Y.J = l then Y.donors n A.additions d else 0))

end Reserve

/-- The ordinary matrix includes equal-length cancellations. All reserved
receivers, periodic donors and dedicated donors are accounted separately. -/
structure Flow (Y : Reserve h) (A : Book n m q h long M U) where
  flow : ℕ → ℕ → ℕ
  row : ∀ i, (∑ l ∈ range (h+2), flow i l) + Y.reservedRows A i = rods n q i
  col : ∀ l, (∑ i ∈ range (q+2), flow i l) + Y.reservedCols A l = A.targets l

end
end Furedi.Outer.Design
