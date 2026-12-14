import FGraph

/-!
# Exact flows on adjacent Boolean ranks

Throughout these modules the adjacent ranks are u and u+1. We use the
unnormalized hypergeometric tail, truncating at the size of the complement
of the upper endpoint. This also covers ranks above the middle.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}

/-- The r-sets with exactly i elements outside y. -/
def shell (r i : ℕ) (y : Cube n) : Finset (Cube n) :=
  (lev n r).filter fun x => (x \ y).card = i

/-- On an edge z ↗ y, these sets contain the newly added element. -/
def testA (r i : ℕ) (z y : Cube n) : Finset (Cube n) :=
  (lev n r).filter fun x => (x \ z).card = i+1 ∧ (x \ y).card = i

/-- On an edge z ↗ y, these sets omit the newly added element. -/
def testB (r i : ℕ) (z y : Cube n) : Finset (Cube n) :=
  (lev n r).filter fun x => (x \ z).card = i+1 ∧ (x \ y).card = i+1

@[simp] lemma mem_shell : x ∈ shell r i y ↔ x.card = r ∧ (x \ y).card = i := by
  simp [shell]

@[simp] lemma mem_testA : x ∈ testA r i z y ↔
    x.card = r ∧ (x \ z).card = i+1 ∧ (x \ y).card = i := by simp [testA]

@[simp] lemma mem_testB : x ∈ testB r i z y ↔
    x.card = r ∧ (x \ z).card = i+1 ∧ (x \ y).card = i+1 := by simp [testB]

lemma testA_subset (r i : ℕ) (z y : Cube n) : testA r i z y ⊆ lev n r :=
  filter_subset _ _

lemma testB_subset (r i : ℕ) (z y : Cube n) : testB r i z y ⊆ lev n r :=
  filter_subset _ _

def tail (n u r i : ℕ) : ℕ :=
  ∑ d ∈ Ico (i+1) (min r (n-(u+1))+1), (u+1).choose (r-d) * (n-(u+1)).choose d

def avg (S : Finset (Cube n)) (m : Cube n → ℝ) : ℝ :=
  (∑ x ∈ S, m x) / S.card

/-- The signed correction to subtract from the uniform edge weight. -/
def correction (u : ℕ) (B : ℝ) (m : Cube n → ℝ) (z y : Cube n) : ℝ :=
  ∑ r ∈ range (u+1), ∑ i ∈ range (min r (n-(u+1))),
    (tail n u r i:ℝ) / B * (avg (testA r i z y) m - avg (testB r i z y) m)

/-- Relative change of density at a vertex of rank u. -/
def delta (u : ℕ) (B : ℝ) (m : Cube n → ℝ) (z : Cube n) : ℝ :=
  ∑ r ∈ range (u+1),
    (n.choose r:ℝ) / B * (avg (z.powersetCard r) m - avg (lev n r) m)

/-- Copies with the same label are distinguished by the index type. -/
def counts {α : Type*} [Fintype α] (X : α → Cube n) (x : Cube n) : ℝ :=
  ((univ.filter fun a => X a = x).card:ℝ)

/-- Disjoint sum of the full adjacent rank and an arbitrary family of extras. -/
def sources {α : Type*} (u : ℕ) (X : α → Cube n) :
    (↥(lev n u) ⊕ α) → Cube n :=
  Sum.elim Subtype.val X

end Furedi.ExactFlow
