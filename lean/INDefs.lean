import EXDefs

/-!
# The inner band and the central matching

A label is a request for an entire half-chain. The full rank at the
first step supplies labels through top, with no use of its vertices
inside the band. All other input ranks supply genuine adjacent links.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Inner

variable {n q h m u : ℕ} {A ι : Type*}

/-- The extra labels at source rank u. The other labels at rank q
are already represented by the first full rank. -/
def extra [Fintype A] (τ : A → ℕ) (top : ↥(lev n q) ↪ A) (u : ℕ) : Finset A :=
  univ.filter fun a => τ a + q = u ∧ a ∉ univ.image top

/-- Exactly the success event for one deterministic shadow instance. -/
def Step [Fintype A] (τ : A → ℕ) (rep : A → Cube n)
    (top : ↥(lev n q) ↪ A) (u : ℕ) : Prop :=
  ∃ f : (↥(lev n u) ⊕ ↥(extra τ top u)) ≃ ↥(lev n (u+1)),
    ∀ a, ExactFlow.sources u (fun i : ↥(extra τ top u) => rep i.val) a ⊆ (f a).val

/-- A chain decomposition of a specified region. Empty pieces are
allowed, for example when a short outer segment has type zero. -/
structure Decomp (region : Cube n → Prop) (block : A → Finset (Cube n)) : Prop where
  inside : ∀ a x, x ∈ block a → region x
  cover : ∀ x, region x → ∃ a, x ∈ block a
  unique : ∀ a b x, x ∈ block a → x ∈ block b → a = b
  chain : ∀ a x y, x ∈ block a → y ∈ block a → x ⊆ y ∨ y ⊆ x

structure Band (q h m : ℕ) (τ : A → ℕ) (rep : A → Cube n) where
  block : A → Finset (Cube n)
  part : Decomp (fun x => q < x.card ∧ x.card ≤ m) block
  size : ∀ a, (block a).card = h - τ a
  above : ∀ a x, x ∈ block a → rep a ⊆ x
  ending : A ≃ ↥(lev n m)
  ending_mem : ∀ a, (ending a).val ∈ block a

/-- The left and right endpoints of all exchangeable pairs are disjoint. -/
structure Pairs (ι A : Type*) where
  left : ι ↪ A
  right : ι ↪ A
  disjoint : ∀ i j, left i ≠ right j

def Pairs.Paired (P : Pairs ι A) (a : A) : Prop :=
  ∃ i, P.left i = a ∨ P.right i = a

/-- One choice of the outer segments after orienting the exchangeable pairs.
A true bit gives the longer segment to the left label. -/
structure Pieces (q : ℕ) (τ : A → ℕ) (rep : A → Cube n) (P : Pairs ι A)
    (long : Bool) (θ : ι → Bool) where
  block : A → Finset (Cube n)
  part : Decomp (fun x => x.card ≤ q) block
  below : ∀ a x, x ∈ block a → x ⊆ rep a
  left_size : ∀ i, (block (P.left i)).card = τ (P.left i) + if θ i then 1 else 0
  right_size : ∀ i, (block (P.right i)).card = τ (P.right i) + if θ i then 0 else 1
  fixed_size : ∀ a, ¬P.Paired a → (block a).card = τ a + if long then 1 else 0

def Flexible (q : ℕ) (τ : A → ℕ) (rep : A → Cube n) (P : Pairs ι A)
    (long : Bool) : Prop :=
  ∀ θ : ι → Bool, Nonempty (Pieces q τ rep P long θ)

/-- Chains are indexed by their unique vertex of rank m. Thus the result
records the specified central matching as well as the length balance. -/
structure CentralPartition (π : ↥(lev n m) ≃ ↥(lev n (m+1))) where
  block : ↥(lev n m) → Finset (Cube n)
  part : Decomp (fun _ => True) block
  balance : ∀ a b, (block a).card ≤ (block b).card + 1
  central : ∀ a, a.val ∈ block a ∧ (π a).val ∈ block a

end Furedi.Inner
