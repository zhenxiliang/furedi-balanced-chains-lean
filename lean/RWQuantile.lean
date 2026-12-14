import HGAxes

/-!
# Scaled quantile tables

Coordinates use a common positive integral scale S. No box condition
is imposed on cells entirely past the occupied prefix. Lower bounds
may use any collection of certified full cells. Upper bounds charge
the whole width of every possible cell, including the final partial one.
-/
namespace Furedi.Outer.Design
open Finset
open scoped Classical
noncomputable section

structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Box

def lowMin (B : Box) := B.c-B.b
def lowMax (B : Box) := B.d-B.a
def highMin (B : Box) := B.a-B.d
def highMax (B : Box) := B.b-B.c
def Holds (B : Box) (i l : ℕ) : Prop := B.a ≤ i ∧ i ≤ B.b ∧ B.c ≤ l ∧ l ≤ B.d

end Box

structure Grid where
  N : ℕ
  S : ℕ
  z : ℕ → ℕ
  box : ℕ → Box
  full : ℕ → Bool

namespace Grid
variable (G : Grid)

def width (e : ℕ) := G.z (e+1) - G.z e

def lower (f : Box → ℕ) :=
  ∑ e ∈ range G.N, if G.full e then G.width e * f (G.box e) else 0

def upper (f : Box → ℕ) :=
  ∑ e ∈ range G.N, G.width e * f (G.box e)

/-- A strict lower cut at x, and an inclusive upper cut at x. -/
def beforeLow (x : ℕ) : ℕ :=
  G.lower (fun B => if B.lowMax < x then B.lowMin else 0)

def throughLow (x : ℕ) : ℕ :=
  G.upper (fun B => if B.lowMin ≤ x then B.lowMax else 0)

/-- Upper bound for the supply from original lengths strictly below x. -/
def beforeHigh (x : ℕ) : ℕ :=
  G.upper (fun B => if B.a < x then B.highMax else 0)

/-- Lower bound for the supply with target lengths at most x. -/
def throughHigh (x : ℕ) : ℕ :=
  G.lower (fun B => if B.d ≤ x then B.highMin else 0)

/-- The integer tests on one axis. The last active cell only needs
to reach the actual population, not the end of the nominal cell. -/
def Axis (f : ℕ → ℕ) (n e a b : ℕ) : Prop :=
  before f a * G.S ≤ G.z e ∧
    min (G.z (e+1)) (before f n * G.S) ≤ before f (b+1) * G.S

structure Valid (f g : ℕ → ℕ) (n m : ℕ) : Prop where
  same : before f n = before g m
  scale : 0 < G.S
  zero : G.z 0 = 0
  ordered : ∀ e<G.N, G.z e ≤ G.z (e+1)
  finish : before f n * G.S ≤ G.z G.N
  whole : ∀ e<G.N, G.full e → G.z (e+1) ≤ before f n * G.S
  rows : ∀ e<G.N, G.z e < before f n * G.S → G.Axis f n e (G.box e).a (G.box e).b
  cols : ∀ e<G.N, G.z e < before f n * G.S → G.Axis g m e (G.box e).c (G.box e).d

end Grid

namespace Axes
variable {n m q h : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A} (Z : Axes F)

abbrev ValidGrid (high : Bool) (G : Grid) :=
  G.Valid (if high then Z.highRod else Z.lowRod)
    (if high then Z.highGoal else Z.lowGoal) (q+2) (h+2)

end Axes
end
end Furedi.Outer.Design
