import RWClass

/-!
# Integer data for the high-dimensional construction

All counts are unnormalized. Positions in the numerical arrays start
at rank or length one, except for type zero. A cumulative type count
at index t includes exactly the types strictly below t.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

/-- Original rods by length, including the bottom singleton count. -/
def rods (n q i : ℕ) : ℕ :=
  if 0 < i ∧ i ≤ q+1 then
    n.choose (q+1-i) - if i = q+1 then 0 else n.choose (q-i)
  else 0

def firstCount (n q : ℕ) := n.choose q - n.choose (q-1)
def gapCount (n q : ℕ) := n.choose (q+1) - n.choose q
def exchange (n X : ℕ) := min X (W n-X)
def firstPairs (n q X : ℕ) := min (exchange n X) (firstCount n q)
def mixedPairs (n q X : ℕ) := min (n.choose (q-1)) (exchange n X - firstCount n q)
def extraPairs (n q X : ℕ) := exchange n X - n.choose q

structure Base (n m q h X : ℕ) (long : Bool) : Prop where
  params : Params n m q h
  split : 2^(n-1) = h*W n+X
  rem : X ≤ W n
  mode : if long then W n ≤ 2*X else 2*X ≤ W n
  height : 40 ≤ h
  space : n.choose (q+1) ≤ n.choose q + n.choose (q-5)
  first : firstCount n q ≤ gapCount n q
  pay : firstCount n q ≤ n.choose (q+2) - n.choose (q+1)
  spare : n.choose (q-1) + n.choose (q+2) ≤ W n

/-- The main positive types are the highest N(q-1) demands, truncated
inside the first occupied type if necessary. -/
def mainBefore (n q h t : ℕ) := n.choose (q-1) + n.choose (q + min t h) - W n
def picked (n q h t : ℕ) := mainBefore n q h (t+1) - mainBefore n q h t

/-- Among those main positive types, switches are apportioned by exact
integer division of cumulative counts. -/
def pairBefore (n q h X t : ℕ) :=
  mainBefore n q h t * mixedPairs n q X / n.choose (q-1)

def pickedPairs (n q h X t : ℕ) := pairBefore n q h X (t+1) - pairBefore n q h X t
def pickedFixed (n q h X t : ℕ) := picked n q h t - pickedPairs n q h X t

/-- The two class tables before any choice of actual rod lengths. -/
structure Book (n m q h : ℕ) (long : Bool) (M U : Type) [Fintype M] [Fintype U] where
  main : M → Tile
  mainQty : M → ℕ
  extra : U → Tile
  extraQty : U → ℕ
  mainFit : ∀ i, (main i).fits h
  extraFit : ∀ i, (extra i).fits h
  zero : ∀ i, (main i).left = 0
  positive : ∀ i, 0 < (main i).len long
  hits : ∀ t < h, (∑ i, mainQty i * (main i).hits t) +
    (∑ i, extraQty i * (extra i).hits t) = demand n q t
  pairs : (∑ i, mainQty i * switches (main i)) + (∑ i, extraQty i * switches (extra i)) +
    (if long then 2^(n-1) else h*W n) = (if long then (h+1)*W n else 2^(n-1))
  total : ∑ i, mainQty i = n.choose q

namespace Book
variable (B : Book n m q h long M U)

def targets (i : ℕ) := ∑ a, if (B.main a).len long = i then B.mainQty a else 0
def additions (i : ℕ) := ∑ a, if (B.extra a).len long = i then B.extraQty a else 0

end Book

end Furedi.Outer.Design
