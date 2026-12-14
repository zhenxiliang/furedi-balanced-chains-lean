import OXDefs
import INAbstract
import EXFarDefs

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R] [Fintype A] {τ : A → ℕ} {top : R ↪ A} {rep : A → Site b q}

def reserve (τ : A → ℕ) (top : R ↪ A) (q u : ℕ) : Finset A :=
  univ.filter (fun a => τ a + q = u ∧ a ∉ univ.image top)

def weight (τ : A → ℕ) (top : R ↪ A) (rep : A → Site b q) (u : ℕ) (x : Site b q) :=
  ((reserve τ top q u).filter fun a => rep a = x).card

/-- Integer-only hypotheses for the inner band and its representatives. -/
structure Tickets (n m h : ℕ) (b : R → ℕ) (τ : A → ℕ) (top : R ↪ A)
    (rep : A → Site b q) : Prop where
  dim : 121 ≤ n
  odd : n = 2*m+1
  cut : q+h=m
  depth : 0<h
  low : 43*n ≤ 100*q
  near : 100*h^2 ≤ 49*n
  inv : Inventory n q b
  kind : ∀ a, τ a<h
  zero : ∀ i, τ (top i) = 0
  head : ∀ i, rep (top i) = Site.top inv.born i
  sizes : ∀ t<h, (univ.filter fun a => τ a=t).card =
    if t=0 then n.choose (q+1) else n.choose (q+t+1) - n.choose (q+t)
  twice : ∀ u∈Ico q m, ∀ x, weight τ top rep u x ≤ 2
  special : (∀ x : Site b q, x.rank=q → weight τ top rep q x=0) ∨
    ((∀ x : Site b q, x.rank=q → weight τ top rep q x≤1) ∧
     (∀ x : Site b q, x.rank<q → q<x.rank+5 → weight τ top rep q x=0))

variable {K : Type} [Fintype K]
def Jump (n : ℕ) (low high : K ↪ Site b q) : Prop :=
  279 ≤ n ∧ ∃ u, u<n ∧
    ((FarZone n u ∧ (∀ i, (low i).rank + 4 ≤ u) ∧
        (∀ i, u+5 ≤ (high i).rank) ∧ 2*W n ≤ Fintype.card K * n^2) ∨
     (∃ r t, r≤u ∧ u+1≤t ∧ (∀ i, (low i).rank = r) ∧ (∀ i, (high i).rank = t) ∧
        0<Fintype.card K ∧ sideCost n u r (Fintype.card K) +
          sideCost n (n-(u+1)) (n-t) (Fintype.card K) ≤ 1))

def Joined {G : Type} {K : G → Type} (le : Site b q → Site b q → Prop)
    (low high : ∀ g, K g ↪ Site b q) : Prop :=
  ∀ g, ∃ σ : Equiv.Perm (K g), ∀ i, le (low g i) (high g (σ i))

end
end Furedi.Outer
