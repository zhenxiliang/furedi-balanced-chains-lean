import Statements
namespace Question.Fault
open Finset
open scoped Classical
noncomputable section
def nonzero : Prop := ∀ n : ℕ, 0 < n → enumerated n

def shiftDimension : Prop := ∀ n : ℕ, enumerated (n+1)

def evenOnly : Prop := ∀ n : ℕ, enumerated (2*n)

def truncate : Prop := ∀ n : ℕ, n ≤ 4202 → enumerated n

def distributionFewer : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2) - 1) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def distributionMore : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2) + 1) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def distributionEmpty : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).card = 0) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def distributionComparable : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∧ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def distributionCoverage : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃ j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def distributionOnlyEmpty : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∃! j, (∅ : Finset (Fin n)) ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def distributionBalance : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 2)

def distributionDimension : Prop :=
  ∀ n : ℕ, n ≥ 53 → ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def bestFewer : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2) - 1) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def bestMore : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2) + 1) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def bestEmpty : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).card = 0) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def bestComparable : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∧ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def bestCoverage : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃ j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def bestOnlyEmpty : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∃! j, (∅ : Finset (Fin n)) ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def bestBalance : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 2)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def bestDimension : Prop :=
  ∀ n : ℕ, n ≥ 53 →
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def labelsFewer : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2) - 1) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2) - 1) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def labelsMore : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2) + 1) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2) + 1) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def labelsEmpty : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).card = 0 ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def labelsComparable : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∧ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def labelsCoverage : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃ j, u ∈ B j)

def labelsOnlyEmpty : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∃! j, (∅ : Finset (Fin n)) ∈ B j)

def labelsBalance : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 2) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def labelsDimension : Prop :=
  ∀ n : ℕ, n ≥ 53 → ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def baseline : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = (2^n + 1) / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def remainder : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < (2^n + 1) % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def inclusive : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val ≤ 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def condition : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 0 else 1) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def points : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card - 1 = 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def weaker : Prop :=
  ∀ n : ℕ, ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
    (∀ j, (B j).Nonempty) ∧
    (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
    (∀ u, ∃! j, u ∈ B j) ∧
    (∀ j, (B j).card ≤ 2^n / n.choose (n/2) +
      if j.val < 2^n % n.choose (n/2) then 1 else 0) ∧
    (∀ j k, (B j).card ≤ (B k).card + 1)

def strict : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) < t)

def reverse : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → t ≤ n.choose (n/2))

def competitor : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃! j, u ∈ D j) → n.choose (n/2) ≤ t)

def comparisonPositive : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, 0<t → ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) ≤ t)

def comparisonEmpty : Prop :=
  ∀ n : ℕ,
    (∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)) ∧
    (∀ t : ℕ, ∀ D : Fin t → Finset (Finset (Fin n)),
      (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
      (∃ j, (∅ : Finset (Fin n)) ∈ D j) → n.choose (n/2) ≤ t)

def wrongTotal : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n + 1 →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def positive : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∀ j, 0<lengths j) → (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def orderedLengths : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    Monotone lengths → (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card = lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def losesLabels : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ ∃ k, (B j).card = lengths k) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def looseLabels : Prop :=
  ∀ n : ℕ, ∀ lengths : Fin (n.choose (n/2)) → ℕ,
    (∑ j, lengths j) = 2^n →
    (∀ j k, lengths j ≤ lengths k + 1) →
    ∃ B : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ j, (B j).Nonempty ∧ (B j).card ≤ lengths j) ∧
      (∀ j, ∀ u ∈ B j, ∀ v ∈ B j, u ⊆ v ∨ v ⊆ u) ∧
      (∀ u, ∃! j, u ∈ B j)

def exclude53 : Prop :=
  ∀ n m : ℕ, 53 < n → n = 2*m+1 → pin n m

def include51 : Prop :=
  ∀ n m : ℕ, 51 ≤ n → n = 2*m+1 → pin n m

def wrongParity : Prop :=
  ∀ n m : ℕ, 53 ≤ n → n = 2*m → pin n m

def floor : Prop :=
  ∀ n m : ℕ, 53 ≤ n → n = 2*m+3 → pin n m

def finiteOnly : Prop :=
  ∀ n m : ℕ, n ≤ 119 → n = 2*m+1 → pin n m

def noInclusion : Prop := ∀ n m : ℕ, 53 ≤ n → n = 2*m+1 →
  ∀ σ : ↥(level n m) ≃ ↥(level n (m+1)),
    (∀ u, (σ u).val = (σ u).val) →
    ∃ B : ↥(level n m) → Finset (Finset (Fin n)),
      (∀ u, (B u).Nonempty ∧ u.val ∈ B u ∧ (σ u).val ∈ B u) ∧
      (∀ j, ∀ v ∈ B j, ∀ w ∈ B j, v ⊆ w ∨ w ⊆ v) ∧
      (∀ v, ∃! j, v ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)

def reverseInclusion : Prop := ∀ n m : ℕ, 53 ≤ n → n = 2*m+1 →
  ∀ σ : ↥(level n m) ≃ ↥(level n (m+1)),
    (∀ u, (σ u).val ⊆ u.val) →
    ∃ B : ↥(level n m) → Finset (Finset (Fin n)),
      (∀ u, (B u).Nonempty ∧ u.val ∈ B u ∧ (σ u).val ∈ B u) ∧
      (∀ j, ∀ v ∈ B j, ∀ w ∈ B j, v ⊆ w ∨ w ⊆ v) ∧
      (∀ v, ∃! j, v ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)

def loseUpper : Prop := ∀ n m : ℕ, 53 ≤ n → n = 2*m+1 →
  ∀ σ : ↥(level n m) ≃ ↥(level n (m+1)),
    (∀ u, u.val ⊆ (σ u).val) →
    ∃ B : ↥(level n m) → Finset (Finset (Fin n)),
      (∀ u, (B u).Nonempty ∧ u.val ∈ B u ∧ u.val ∈ B u) ∧
      (∀ j, ∀ v ∈ B j, ∀ w ∈ B j, v ⊆ w ∨ w ⊆ v) ∧
      (∀ v, ∃! j, v ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)

def loseLower : Prop := ∀ n m : ℕ, 53 ≤ n → n = 2*m+1 →
  ∀ σ : ↥(level n m) ≃ ↥(level n (m+1)),
    (∀ u, u.val ⊆ (σ u).val) →
    ∃ B : ↥(level n m) → Finset (Finset (Fin n)),
      (∀ u, (B u).Nonempty ∧ (σ u).val ∈ B u ∧ (σ u).val ∈ B u) ∧
      (∀ j, ∀ v ∈ B j, ∀ w ∈ B j, v ⊆ w ∨ w ⊆ v) ∧
      (∀ v, ∃! j, v ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)

def someMatching : Prop := ∀ n m : ℕ, 53 ≤ n → n = 2*m+1 →
  ∃ σ : ↥(level n m) ≃ ↥(level n (m+1)),
    (∀ u, u.val ⊆ (σ u).val) →
    ∃ B : ↥(level n m) → Finset (Finset (Fin n)),
      (∀ u, (B u).Nonempty ∧ u.val ∈ B u ∧ (σ u).val ∈ B u) ∧
      (∀ j, ∀ v ∈ B j, ∀ w ∈ B j, v ⊆ w ∨ w ⊆ v) ∧
      (∀ v, ∃! j, v ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)

def pinBalance : Prop := ∀ n m : ℕ, 53 ≤ n → n = 2*m+1 →
  ∀ σ : ↥(level n m) ≃ ↥(level n (m+1)),
    (∀ u, u.val ⊆ (σ u).val) →
    ∃ B : ↥(level n m) → Finset (Finset (Fin n)),
      (∀ u, (B u).Nonempty ∧ u.val ∈ B u ∧ (σ u).val ∈ B u) ∧
      (∀ j, ∀ v ∈ B j, ∀ w ∈ B j, v ⊆ w ∨ w ⊆ v) ∧
      (∀ v, ∃! j, v ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 2)

def pinCover : Prop := ∀ n m : ℕ, 53 ≤ n → n = 2*m+1 →
  ∀ σ : ↥(level n m) ≃ ↥(level n (m+1)),
    (∀ u, u.val ⊆ (σ u).val) →
    ∃ B : ↥(level n m) → Finset (Finset (Fin n)),
      (∀ u, (B u).Nonempty ∧ u.val ∈ B u ∧ (σ u).val ∈ B u) ∧
      (∀ j, ∀ v ∈ B j, ∀ w ∈ B j, v ⊆ w ∨ w ⊆ v) ∧
      (∀ v, ∃ j, v ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)

def pinOrder : Prop := ∀ n m : ℕ, 53 ≤ n → n = 2*m+1 →
  ∀ σ : ↥(level n m) ≃ ↥(level n (m+1)),
    (∀ u, u.val ⊆ (σ u).val) →
    ∃ B : ↥(level n m) → Finset (Finset (Fin n)),
      (∀ u, (B u).Nonempty ∧ u.val ∈ B u ∧ (σ u).val ∈ B u) ∧
      (∀ j, ∀ v ∈ B j, ∀ w ∈ B j, v ⊆ w ∧ w ⊆ v) ∧
      (∀ v, ∃! j, v ∈ B j) ∧
      (∀ j k, (B j).card ≤ (B k).card + 1)

def noMatching : Prop :=
  ∀ {n m : ℕ}, n = 2*m+1 →
    ∀ σ : ↥(level n m) ≃ ↥(level n (m+1)), ∀ u, u.val ⊆ (σ u).val

def sharpness : Prop :=
  ∀ {n t : ℕ}, ∀ D : Fin t → Finset (Finset (Fin n)),
    (∀ j, ∀ u ∈ D j, ∀ v ∈ D j, u ⊆ v ∨ v ⊆ u) →
    (∀ u, ∃ j, u ∈ D j) → n.choose (n/2) = t

def dimension52 : Prop := ∀ {n : ℕ}, n ≤ 51 → enumerated n

def dimension4202 : Prop := ∀ n : ℕ, n ≤ 4203 → enumerated n

def doubleStep : Prop := ∀ {t : ℕ}, enumerated (2*t+1) → enumerated (2*t+3)

def height400 : Prop := ∀ n m : ℕ, 407435 ≤ n → n = 2*m+1 → pin n m

def height10000 : Prop := ∀ n m : ℕ, 254647907 ≤ n → n = 2*m+1 → pin n m

end
end Question.Fault
