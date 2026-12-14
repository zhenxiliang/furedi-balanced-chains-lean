import RWFlow

/-! Cumulative volume tests on the ordinary integer matrix.

For high rods the sort key is (original length, starting depth).
A rare donor contributes a special strip with key (K₀,J+d).
Prior demand and supply values use strict inequalities. The inclusive
upper endpoint is obtained by advancing the second coordinate by one.
-/
namespace Furedi.Outer.Design
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section

variable {n m q h : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

abbrev Position := Lex (ℕ × ℕ)
def pos (i l : ℕ) : Position := toLex (i,l)

namespace Reserve
variable (Y : Reserve h) (A : Book n m q h long M U)

def pick (d : ℕ) := if d ∈ Y.lengths then Y.reservedExtra n A.additions d else 0

def left (d : ℕ) := A.additions d - Y.pick A d

def pin (d : ℕ) := if Y.periodic n A.additions d then Y.C d else d

def rare (d : ℕ) := if Y.periodic n A.additions d then 0 else A.additions d

def special (k : Position) :=
  ∑ d ∈ Y.lengths, if pos Y.K₀ (Y.J+d) < k then
    Y.rare A d * (Y.K₀ - (Y.J+d)) else 0

def supplements (x : ℕ) := ∑ d ∈ range (Y.d₁+1),
  if d < x then Y.left A d * d else 0

end Reserve

namespace Flow
variable (F : Flow Y A)

def low (x : ℕ) :=
  ∑ i ∈ range (q+2), ∑ l ∈ range (h+2),
    if l-i < x then F.flow i l * (l-i) else 0

def high (k : Position) :=
  ∑ i ∈ range (q+2), ∑ l ∈ range (h+2),
    if pos i l < k then F.flow i l * (i-l) else 0

def demandVol (x : ℕ) := F.low x + Y.supplements A x

def supplyVol (k : Position) := F.high k + Y.special A k

def Source (i l : ℕ) : Prop :=
  (i < q+2 ∧ l < h+2 ∧ 0 < F.flow i l ∧ l < i) ∨
  (∃ d ∈ Y.lengths, 0 < Y.rare A d ∧ i = Y.K₀ ∧ l = Y.J+d ∧ l < i)

def Cross (d i l : ℕ) : Prop :=
  F.demandVol d < F.demandVol (d+1) ∧
  F.supplyVol (pos i l) < F.demandVol (d+1) ∧ F.demandVol d < F.supplyVol (pos i (l+1))

/-- The numerical tests can be made before resolving any label ties.
Only active cells of the ordinary integer matrix enter the support
conditions. The common cap applies also to the periodic strips. -/
structure Check (F : Flow Y A) where
  cap : ℕ → ℕ
  extras : ∀ i, Y.d₁ < i → A.additions i = 0
  low : ∀ i<q+2, ∀ l<h+2, 0 < F.flow i l → i < l →
    i+8 ≤ Y.J ∧ Y.d₀ ≤ l-i ∧ l-i ≤ Y.d₁
  high : ∀ i<q+2, ∀ l<h+2, 0 < F.flow i l → l < i → Y.J ≤ l
  ceiling : ∀ d≤Y.d₁, cap d ≤ h+1
  regular : ∀ d ∈ Y.lengths, Y.periodic n A.additions d →
    Y.J ≤ cap d ∧ cap d + d + 8 ≤ Y.J + Y.C d
  window : ∀ d ∈ Y.lengths, ∀ i l, F.Source i l → F.Cross d i l →
    l ≤ cap d ∧ cap d + d + 8 ≤ i

end Flow
end
end Furedi.Outer.Design
