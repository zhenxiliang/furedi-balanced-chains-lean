import EXDefs
import Mathlib.Data.Real.Sqrt

/-! Local tests used by the deterministic bounds for the edge corrections. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

structure ShadowZone (n u : ℕ) : Prop where
  dim : 121 ≤ n
  low : 43*n ≤ 100*u
  mid : u+1 ≤ n/2
  near : ((n/2-u:ℕ):ℝ) ≤ (7/10)*√(n:ℝ)

def Skips (u b : ℕ) (m : Cube n → ℝ) : Prop :=
  ∀ x, x.card ≤ u → u+1 < x.card+b → m x = 0

/-- Either both families skip the adjacent rank, or only the first one
may use it and all other jumps have length at least six. -/
def ShadowPattern (u : ℕ) (m₁ m₂ : Cube n → ℝ) : Prop :=
  (Skips u 2 m₁ ∧ Skips u 2 m₂) ∨
    ((∀ x, x.card < u → u+1 < x.card+6 → m₁ x = 0) ∧ Skips u 6 m₂)

def shadowRad (n D : ℕ) : ℝ := √(41*(n:ℝ)/(100*D))

def ShadowTests (u : ℕ) (m : Cube n → ℝ) (p : ℕ → ℝ) (z y : Cube n) : Prop :=
  ∀ r ≤ u, ∀ i < min r (n-(u+1)),
    if r = u ∧ i = 0 then
      avg (testA r i z y) m - avg (testB r i z y) m ≤ 95/100
    else
      avg (testA r i z y) m ≤ p r + shadowRad n (testA r i z y).card ∧
      p r - shadowRad n (testB r i z y).card ≤ avg (testB r i z y) m

def farRad (n : ℕ) (p : ℝ) (D : ℕ) : ℝ := √(2*p*(85*(n:ℝ)/100)/D)

def farBias (n D : ℕ) : ℝ := 2*(85*(n:ℝ)/100)/(3*D)

/-- Bernstein tests on a prescribed set of active ranks. -/
structure FarTests (u : ℕ) (S : Finset ℕ) (m : Cube n → ℝ) (p : ℕ → ℝ)
    (z y : Cube n) : Prop where
  vertex : ∀ r ∈ S,
    p r - farRad n (p r) (z.powersetCard r).card ≤ avg (z.powersetCard r) m
  pair : ∀ r ∈ S, ∀ i < min r (n-(u+1)),
    avg (testA r i z y) m ≤ p r + (farRad n (p r) (testA r i z y).card +
      farBias n (testA r i z y).card) ∧
    p r - farRad n (p r) (testB r i z y).card ≤ avg (testB r i z y) m

end Furedi.ExactFlow
