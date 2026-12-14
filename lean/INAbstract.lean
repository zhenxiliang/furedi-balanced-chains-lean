import INDefs

/-!
# Outer pieces before choosing actual Boolean labels

Only forward comparisons between sites are needed. An injective,
order-preserving placement covering the outer band transports all
pieces and their representative labels simultaneously.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Outer

variable {n q h m u r : ℕ} {A ι X : Type*} {τ : A → ℕ} {rep : A → X}
    {P : Inner.Pairs ι A} {long : Bool} {θ : ι → Bool} {le : X → X → Prop}

structure AbstractPieces (le : X → X → Prop) (τ : A → ℕ) (rep : A → X)
    (P : Inner.Pairs ι A) (long : Bool) (θ : ι → Bool) where
  block : A → Finset X
  cover : ∀ x, ∃ a, x ∈ block a
  unique : ∀ a b x, x ∈ block a → x ∈ block b → a = b
  chain : ∀ a x y, x ∈ block a → y ∈ block a → le x y ∨ le y x
  below : ∀ a x, x ∈ block a → le x (rep a)
  left_size : ∀ i, (block (P.left i)).card = τ (P.left i) + if θ i then 1 else 0
  right_size : ∀ i, (block (P.right i)).card = τ (P.right i) + if θ i then 0 else 1
  fixed_size : ∀ a, ¬P.Paired a → (block a).card = τ a + if long then 1 else 0

def AbstractFlexible (le : X → X → Prop) (τ : A → ℕ) (rep : A → X)
    (P : Inner.Pairs ι A) (long : Bool) : Prop :=
  ∀ θ : ι → Bool, Nonempty (AbstractPieces le τ rep P long θ)

def AbstractPieces.realize (C : AbstractPieces le τ rep P long θ) (f : X → Cube n)
    (inj : Function.Injective f) (inside : ∀ x, (f x).card ≤ q)
    (onto : ∀ y : Cube n, y.card ≤ q → ∃ x, f x = y)
    (mono : ∀ x y, le x y → f x ⊆ f y) :
    Inner.Pieces q τ (f ∘ rep) P long θ where
  block a := (C.block a).image f
  part := by
    constructor
    · intro a x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact inside z
    · intro x hx
      obtain ⟨z,rfl⟩ := onto _ hx
      obtain ⟨a,ha⟩ := C.cover z
      exact ⟨a,mem_image_of_mem _ ha⟩
    · intro a b x hx hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨w,hw,e⟩ := mem_image.mp hy
      exact C.unique _ _ _ hz (inj e ▸ hw)
    · intro a x y hx hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact (C.chain a z w hz hw).imp (mono _ _) (mono _ _)
  below a x hx := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mono _ _ (C.below a z hz)
  left_size i := (card_image_of_injective _ inj).trans (C.left_size i)
  right_size i := (card_image_of_injective _ inj).trans (C.right_size i)
  fixed_size a ha := (card_image_of_injective _ inj).trans (C.fixed_size a ha)

theorem AbstractFlexible.realize (F : AbstractFlexible le τ rep P long) (f : X → Cube n)
    (inj : Function.Injective f) (inside : ∀ x, (f x).card ≤ q)
    (onto : ∀ y : Cube n, y.card ≤ q → ∃ x, f x = y)
    (mono : ∀ x y, le x y → f x ⊆ f y) :
    Inner.Flexible q τ (f ∘ rep) P long := by
  intro θ
  obtain ⟨C⟩ := F θ
  exact ⟨C.realize f inj inside onto mono⟩

end Furedi.Outer
