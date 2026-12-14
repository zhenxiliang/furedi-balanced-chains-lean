import FRouted

namespace Furedi
open BooleanExtensions Finset
open scoped Classical

/-- Between the chosen pieces of two distinct ranks the upper shadow of
a subfamily occupies at least its fraction of the starting block. -/
def Shadow {n : ℕ} (A B : Finset (Cube n)) : Prop :=
  ∀ T : Finset (Cube n), T ⊆ A →
    T.card * B.card ≤ A.card * (B.filter fun y => ∃ x ∈ T, x ⊂ y).card

structure Cells (n k : ℕ) (a : ℕ → ℕ → ℕ) where
  cell : ℕ → ℕ → Finset (Cube n)
  size : ∀ d, d ≤ k → ∀ j, j ≤ n → (cell d j).card = a j d
  rank : ∀ d, d ≤ k → ∀ j, j ≤ n → ∀ x ∈ cell d j, x.card = j
  sep : ∀ d e, d ≤ k → e ≤ k → ∀ j, j ≤ n →
    ∀ x ∈ cell d j, x ∈ cell e j → d = e
  cover : ∀ x : Cube n, ∃ d, d ≤ k ∧ x ∈ cell d x.card
  jump : ∀ d e, d ≤ k → e ≤ k → ∀ i j, i < j → j ≤ n → Shadow (cell d i) (cell e j)
end Furedi
