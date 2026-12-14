import BlocksLP
import Mathlib.Data.Nat.Choose.Sum

/-!
# Equitable minimum chain partitions of the Boolean lattice
Common definitions for the proof. GPT、甄喜亮、胡涵.
The target chain length is counted in vertices. Consecutive ranks are not required.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
variable {n : ℕ}

def W (n : ℕ) := n.choose (n/2)

def scale (n : ℕ) : ℝ := (n:ℝ)^((1:ℝ)/32)
def eta (n : ℕ) : ℝ := 1/(scale n)^12

def lev (n j : ℕ) : Finset (Cube n) := univ.filter fun X => X.card = j
def edges (n r : ℕ) : Finset (Cube n × Cube n) :=
  ((lev n r) ×ˢ (lev n (r+1))).filter fun xy => xy.1 ⊆ xy.2
def upper (r : ℕ) (x : Cube n) := (lev n (r+1)).filter fun y => x ⊆ y
def lower (r : ℕ) (y : Cube n) := (lev n r).filter fun x => x ⊆ y
def mark (S : Finset (Cube n)) (x : Cube n) : ℝ := if x ∈ S then 1 else 0

@[simp] theorem in_lev {x : Cube n} {j : ℕ} : x ∈ lev n j ↔ x.card = j := by simp [lev]
@[simp] theorem lev_card (n j : ℕ) : (lev n j).card = n.choose j := by
  have h : lev n j = univ.powersetCard j := by ext; simp [mem_powersetCard]
  rw [h,card_powersetCard,card_univ,Fintype.card_fin]

/-- M is a prescribed chain count. It can be strictly larger than the width. -/
class Target where
  count : ℕ → ℕ
  enough : ∀ n, W n ≤ count n

abbrev M [Target] (n : ℕ) : ℕ := Target.count n
variable [Target]
lemma M_lower (n : ℕ) : W n ≤ M n := Target.enough n
lemma M_pos (n : ℕ) : 0 < M n :=
  (Nat.choose_pos (Nat.div_le_self n 2)).trans_le (M_lower n)

/-- The mixing argument requires only three numerical conditions. -/
structure Layout (n k : ℕ) (a : ℕ → ℕ → ℕ) : Prop where
  row : ∀ j, j ≤ n → (∑ d ∈ range (k+1), a j d) = n.choose j
  dense : ∀ j, j ≤ n → ∀ d, d ≤ k → 0 < a j d →
    eta n * n.choose j ≤ (a j d:ℝ)
  outside : ∀ j, j ≤ n → (3*j < n ∨ 2*n < 3*j) →
    ∀ d, d ≤ k → 0 < a j d → a j d = n.choose j

/-- The first k-1 positions (zero based), then P at k-1 and Q at k.
The Q row is split only numerically into g and the remainder. -/
structure Diagram (n k : ℕ) (a : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : Prop extends Layout n k a where
  full : ∀ d, d < k-1 → (∑ j ∈ range (n+1), a j d) = M n
  before : ∀ d, d+1 < k-1 → ∀ j, j ≤ n →
    (∑ i ∈ range (j+1), a i (d+1)) ≤ ∑ i ∈ range j, a i d
  part : ∀ j, j ≤ n → g j ≤ a j k
  total : (∑ i ∈ range (n+1), (a i (k-1) + g i)) = M n
  next : ∀ j, j ≤ n →
    (∑ i ∈ range (j+1), (a i (k-1) + g i)) ≤ ∑ i ∈ range j, a i (k-2)
  last : ∀ j, j ≤ n →
    (∑ i ∈ range (j+1), (a i k - g i)) ≤ ∑ i ∈ range j, a i (k-1)

def Scheduled (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ k * M n ≤ 2^n ∧ 2^n < (k+1)*M n ∧
    ∃ (a : ℕ → ℕ → ℕ) (g : ℕ → ℕ), Diagram n k a g

/-- Rows of increasing Boolean labels, with the entire domain enumerating
the Boolean lattice bijectively. -/
def Partitions (n m : ℕ) (s : Fin m → ℕ) : Prop :=
  ∃ f : (Σ i, Fin (s i)) ≃ Cube n, ∀ i, StrictMono fun j => f ⟨i,j⟩

def uniformSizes (n : ℕ) (i : Fin (M n)) : ℕ :=
  2^n / M n + if i.val < 2^n % M n then 1 else 0

def Uniform (n : ℕ) := Partitions n (M n) (uniformSizes n)

end Furedi
