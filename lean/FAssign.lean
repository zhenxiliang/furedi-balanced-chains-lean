import FTests
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
variable {n k : ℕ}

/-- The whole rank is always an allowed choice of block. -/
def Piece (n k : ℕ) (C : ℕ → ℕ → Finset (Cube n)) (r : ℕ) (A : Finset (Cube n)) :=
  A = lev n r ∨ ∃ d, d ≤ k ∧ A = C d r

def ratio (A : Finset (Cube n)) (r : ℕ) : ℝ := (A.card:ℝ)/n.choose r

structure Assignment (n k : ℕ) (a : ℕ → ℕ → ℕ) where
  cell : ℕ → ℕ → Finset (Cube n)
  size : ∀ d, d ≤ k → ∀ j, j ≤ n → (cell d j).card = a j d
  rank : ∀ d, d ≤ k → ∀ j, j ≤ n → ∀ x ∈ cell d j, x.card = j
  sep : ∀ d e, d ≤ k → e ≤ k → ∀ j, j ≤ n →
    ∀ x ∈ cell d j, x ∈ cell e j → d = e
  cover : ∀ x : Cube n, ∃ d, d ≤ k ∧ x ∈ cell d x.card
  safe : ∀ r, Central n r → ∀ A B,
    Piece n k cell r A → Piece n k cell (r+1) B → A.Nonempty → B.Nonempty →
    ∀ x, Safe r (ratio A r) (ratio B (r+1)) (A ∪ B) x

end Furedi
