/- The reference statements compile in isolation, without any local proof module.
   Required Notice: Copyright (c) 2026 甄喜亮、胡涵
   https://polyformproject.org/licenses/noncommercial/1.0.0 -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

namespace Question
open Finset
open scoped Classical
noncomputable section

def w (n : ℕ) : ℕ := n.choose (n / 2)

def size (n : ℕ) (i : Fin (w n)) :=
  2^n / w n + if i.val < 2^n % w n then 1 else 0

def level (n r : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun x => x.card = r

def enumerated (n : ℕ) : Prop :=
  ∃ σ : (Σ j, Fin (size n j)) ≃ Finset (Fin n),
    ∀ j, ∀ {a b : Fin (size n j)}, a < b → σ ⟨j,a⟩ ⊂ σ ⟨j,b⟩

def ordered : Prop := ∀ n : ℕ, enumerated n

def distribution : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def best : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def labels : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def pin (n m : ℕ) : Prop :=
  ∀ σ : ↥(level n m) ≃ ↥(level n (m+1)),
    (∀ u, u.val ⊆ (σ u).val) →
    ∃ B : ↥(level n m) → Finset (Finset (Fin n)),
      (∀ u, (B u).Nonempty ∧ u.val ∈ B u ∧ (σ u).val ∈ B u) ∧
      (∀ j, ∀ v ∈ B j, ∀ w ∈ B j, v ⊆ w ∨ w ⊆ v) ∧
      (∀ v, ∃! j, v ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)

def matching : Prop :=
  ∀ n m : ℕ, 53 ≤ n → n = 2*m+1 → pin n m

def available : Prop :=
  ∀ {n m : ℕ}, n = 2*m+1 →
    ∃ σ : ↥(level n m) ≃ ↥(level n (m+1)), ∀ u, u.val ⊆ (σ u).val

def sharp : Prop :=
  ∀ {n t : ℕ}, ∀ D : Fin t → Finset (Finset (Fin n)),
    (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
    (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t

def low : Prop := ∀ {n : ℕ}, n ≤ 52 → enumerated n
def compact : Prop := ∀ n : ℕ, n ≤ 4202 → enumerated n
def even : Prop := ∀ {t : ℕ}, enumerated (2*t+1) → enumerated (2*t+2)
def medium : Prop := ∀ n m : ℕ, 407437 ≤ n → n = 2*m+1 → pin n m
def tall : Prop := ∀ n m : ℕ, 254647909 ≤ n → n = 2*m+1 → pin n m

/-- Unlabelled partition in terms of actual sets on an arbitrary finite ground.
    Strict comparison is required for distinct elements. -/
def onSets (α : Type*) [Fintype α] : Prop :=
  ∃ P : Finset (Finset (Set α)),
    P.card = (Fintype.card α).choose (Fintype.card α / 2) ∧
    (∀ B ∈ P, B.Nonempty) ∧
    (∀ B ∈ P, ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → X ⊂ Y ∨ Y ⊂ X) ∧
    (∀ X : Set α, ∃! B, B ∈ P ∧ X ∈ B) ∧
    (∀ B ∈ P, ∀ D ∈ P, |(B.card:ℤ) - D.card| ≤ 1)

abbrev rank (n m : ℕ) := {x : Finset (Fin n) // x.card = m}

/-- No hidden choice of a matching. Labels are the m-subsets themselves. -/
def rawMatching : Prop :=
  ∀ m : ℕ, 26 ≤ m →
    (∃ f : rank (2*m+1) m ≃ rank (2*m+1) (m+1), ∀ x, x.val ⊆ (f x).val) ∧
    ∀ f : rank (2*m+1) m ≃ rank (2*m+1) (m+1),
      (∀ x, x.val ⊆ (f x).val) →
      ∃ B : rank (2*m+1) m → Finset (Finset (Fin (2*m+1))),
        Fintype.card (rank (2*m+1) m) = (2*m+1).choose m ∧
        (∀ x, x.val ∈ B x ∧ (f x).val ∈ B x) ∧
        (∀ i, ∀ X ∈ B i, ∀ Y ∈ B i, X ⊆ Y ∨ Y ⊆ X) ∧
        (∀ X, ∃! i, X ∈ B i) ∧
        (∀ i j, (B i).card ≤ (B j).card + 1)

end
end Question
