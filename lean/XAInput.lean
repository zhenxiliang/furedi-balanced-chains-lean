import OXInput

namespace Furedi.Outer
open Finset BooleanExtensions
open scoped Classical
noncomputable section
variable {R A : Type} [Fintype R] [Fintype A] {q : ℕ}

/-- Direct templates at lower dimensions. Zero requests may fill all unused top labels. -/
structure ShortTickets (n m h : ℕ) (b : R → ℕ) (τ : A → ℕ) (top : R ↪ A)
    (rep : A → Site b q) : Prop where
  dim : 53 ≤ n
  odd : n = 2*m+1
  cut : q+h=m
  depth : 0<h
  inv : Inventory n q b
  kind : ∀ a, τ a<h
  zero : ∀ i, τ (top i) = 0
  head : ∀ i, rep (top i) = Site.top inv.born i
  sizes : ∀ t<h, (univ.filter fun a => τ a=t).card =
    if t=0 then n.choose (q+1) else n.choose (q+t+1) - n.choose (q+t)
  twice : ∀ u∈Ico q m, ∀ x, weight τ top rep u x ≤ 2
  special : (∀ x : Site b q, x.rank=q → weight τ top rep q x=0) ∨
    ((∀ x, weight τ top rep q x≤1) ∧
      (∀ x : Site b q, x.rank<q → weight τ top rep q x=0))

end
end Furedi.Outer
