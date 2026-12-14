import FBase

open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
variable [Target]

/-- Slots 0,...,k-2 of full size, followed by the two cells P,Q. -/
structure Routed (n k : ℕ) where
  cell : ℕ → Finset (Cube n)
  unique : ∀ d e, d ≤ k → e ≤ k → ∀ x, x ∈ cell d → x ∈ cell e → d = e
  cover : ∀ x : Cube n, ∃ d, d ≤ k ∧ x ∈ cell d
  size : ∀ d, d < k-1 → (cell d).card = M n
  link : ℕ → Cube n → Cube n
  next : ∀ d, d+1 < k-1 → ∀ x ∈ cell d, link d x ∈ cell (d+1) ∧ x ⊂ link d x
  inj : ∀ d, d+1 < k-1 → Set.InjOn (link d) (cell d)
  onto : ∀ d, d+1 < k-1 → ∀ y ∈ cell (d+1), ∃ x ∈ cell d, link d x = y
  /-- The joint matching uses all Q and P targets, and all last full sources.
  Sources in P may be unused. -/
  pred : Cube n → Cube n
  low : ∀ y ∈ cell (k-1), pred y ∈ cell (k-2)
  high : ∀ y ∈ cell k, pred y ∈ cell (k-2) ∪ cell (k-1)
  strict : ∀ y ∈ cell (k-1) ∪ cell k, pred y ⊂ y
  separate : Set.InjOn pred ↑(cell (k-1) ∪ cell k : Finset (Cube n))
  pay : ∀ x ∈ cell (k-2), ∃ y ∈ cell (k-1) ∪ cell k, pred y = x

end Furedi
