import INDefs
import OXDefs

/-!
# Integer data for cutting and rewiring the outer rods

Depth zero denotes the top. A segment consists of a local head, the
front of a demand and its back, any of which may have length zero,
except that a nonempty back needs a nonempty front. A supplement has
no local head. Direct moves and unchanged segments need no back.

Labels are fixed before either round of matchings. A zero-length
segment can carry a virtual request with an arbitrary representative.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {R J G A ι : Type} {b : R → ℕ} {q : ℕ}

inductive Token (ι A : Type) where
  | one (a : A)
  | two (a c : A)
  | swap (i : ι)

namespace Token

def Uses (t : Token ι A) (P : Inner.Pairs ι A) (x : A) : Prop :=
  match t with
  | .one a => x = a
  | .two a c => x = a ∨ x = c
  | .swap i => x = P.left i ∨ x = P.right i

def Valid (t : Token ι A) (P : Inner.Pairs ι A) : Prop :=
  match t with
  | .one a => ¬P.Paired a
  | .two a c => ¬P.Paired a ∧ ¬P.Paired c ∧ a ≠ c
  | .swap _ => True

def len (t : Token ι A) (τ : A → ℕ) (P : Inner.Pairs ι A) (long : Bool) : ℕ :=
  match t with
  | .one a => τ a + (if long then 1 else 0)
  | .two a c => τ a + τ c + 2 * (if long then 1 else 0)
  | .swap i => τ (P.left i) + τ (P.right i) + 1

end Token

structure Run (b : R → ℕ) (q : ℕ) where
  rod : R
  depth : ℕ
  len : ℕ
  fits : depth + len ≤ q + 1 - b rod

namespace Run

def Contains (s : Run b q) (d : ℕ) : Prop := s.depth ≤ d ∧ d < s.depth + s.len

def point (s : Run b q) (i : Fin s.len) : Site b q :=
  ⟨s.rod, q - (s.depth + i.val), by have := s.fits; omega, Nat.sub_le _ _⟩

def first (s : Run b q) (h : 0 < s.len) : Site b q := s.point ⟨0,h⟩
def last (s : Run b q) (h : 0 < s.len) : Site b q := s.point ⟨s.len - 1,by omega⟩
def word (s : Run b q) : List (Site b q) := List.ofFn s.point

end Run

inductive Part where
  | head
  | front
  | back
  deriving Fintype, DecidableEq

structure Cuts (b : R → ℕ) (q : ℕ) (J : Type) where
  head : J → Run b q
  front : J → Run b q
  back : J → Run b q
  noBack : ∀ j, (front j).len = 0 → (back j).len = 0

namespace Cuts

variable (C : Cuts b q J)

def run (j : J) : Part → Run b q
  | .head => C.head j
  | .front => C.front j
  | .back => C.back j

def demand (j : J) : ℕ := (C.front j).len + (C.back j).len
def len (j : J) : ℕ := (C.head j).len + C.demand j

def first (j : J) (h : 0 < C.len j) : Site b q :=
  if hh : 0 < (C.head j).len then (C.head j).first hh
  else (C.front j).first (by
    unfold len demand at h
    have := C.noBack j
    omega)

/-- Check only rod numbers, half-open depth intervals and total volume. -/
structure Packed [Fintype J] [Fintype R] : Prop where
  separate : ∀ j k u v, (C.run j u).rod = (C.run k v).rod →
    ∀ d, (C.run j u).Contains d → (C.run k v).Contains d → j = k ∧ u = v
  volume : ∑ j, C.len j = ∑ i, (q + 1 - b i)

/-- The labels and representative marks belong to the initial segments.
A token of length zero puts no condition on the representative. -/
structure Valid (tag : J → Token ι A) (τ : A → ℕ) (rep : A → Site b q)
    (P : Inner.Pairs ι A) (long : Bool) : Prop where
  valid : ∀ j, (tag j).Valid P
  labels : ∀ a, ∃! j, (tag j).Uses P a
  lengths : ∀ j, C.len j = (tag j).len τ P long
  marks : ∀ j a, (tag j).Uses P a → ∀ h : 0 < C.len j, rep a = C.first j h

end Cuts

/-- Each active segment occurs exactly once. The lengths used for
regrouping need only be constant within a group, so a length may have
several independent groups. -/
structure Groups (J G : Type) (K : G → Type) (active : J → Prop) (key : J → ℕ × ℕ) where
  embed : (Σ g, K g) ↪ J
  cover : ∀ j, j ∈ Set.range embed ↔ active j
  aligned : ∀ g (i k : K g), key (embed ⟨g,i⟩) = key (embed ⟨g,k⟩)

namespace Cuts
variable (C : Cuts b q J)

def split (j : J) : Prop := 0 < (C.back j).len
def splitKey (j : J) := ((C.front j).len,(C.back j).len)
def attach (j : J) : Prop := 0 < (C.head j).len ∧ 0 < (C.front j).len
def attachKey (j : J) := (C.demand j,0)

end Cuts

structure Wiring [Fintype J] [Fintype R] (C : Cuts b q J)
    (G₁ : Type) (K₁ : G₁ → Type) (G₂ : Type) (K₂ : G₂ → Type) where
  packed : C.Packed
  splits : Groups J G₁ K₁ C.split C.splitKey
  tails : Groups J G₂ K₂ C.attach C.attachKey

end
end Furedi.Outer.Rewire
