import OXTemplate
import Furedi320

/-!
# Extending an arbitrary central matching using a numerical template

There are no random or geometric hypotheses on a template.  It records
chain lengths and their multiplicities, cuts, transfer groups, their
rank estimates, and the types of the new requests.  The existence of
such a template at a given n is a separate, sufficient condition.

The unconditional large-dimension theorem is in Furedi320.  Neither
that theorem nor this reduction assumes the universal conjecture.
-/
namespace Furedi
open Finset BooleanExtensions Outer Outer.Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 320

/-- A schema for purely numerical input. All data types in the witness
are finite. The positive tag and group counts may be very large. -/
inductive Numerical (n m : ℕ) : Prop where
  | of_wiring {R A ι J G₁ G₂ : Type} [Fintype R] [Fintype A] [Fintype ι]
    [Fintype J] [Fintype G₁] [Fintype G₂] {K₁ : G₁ → Type} {K₂ : G₂ → Type}
    [∀ g,Fintype (K₁ g)] [∀ g,Fintype (K₂ g)] {b : R → ℕ} {q h : ℕ}
    {τ : A → ℕ} {top : R ↪ A} {rep : A → Site b q}
    {P : Inner.Pairs ι A} {long : Bool} {C : Cuts b q J} {tag : J → Token ι A}
    (d : Tickets n m h b τ top rep) (W : Wiring C G₁ K₁ G₂ K₂)
    (V : C.Valid tag τ rep P long)
    (jumps₁ : ∀ g, Jump n (W.low₁ g) (W.high₁ g))
    (jumps₂ : ∀ g, Jump n (W.low₂ g) (W.high₂ g))
    (hc : Fintype.card G₁ + Fintype.card G₂ ≤ n^3) : Numerical n m

variable {n m : ℕ}

theorem Numerical.central (cert : Numerical n m)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (sub : ∀ z,z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  cases cert with
  | of_wiring d W v j₁ j₂ s => exact d.wired W v j₁ j₂ s π sub

theorem Numerical.minimum (cert : Numerical n m) : BalancedMin n := by
  cases cert with
  | of_wiring d W v j₁ j₂ s => exact d.wired_minimum W v j₁ j₂ s

theorem template_family (n m : ℕ) (cert : Numerical n m)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (sub : ∀ z,z.val ⊆ (π z).val) :
    ∃ C : ↥(lev n m) → Finset (Finset (Fin n)),
      (∀ z, (C z).Nonempty ∧ z.val ∈ C z ∧ (π z).val ∈ C z) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i j, (C i).card ≤ (C j).card+1) := by
  obtain ⟨D⟩ := cert.central π sub
  refine ⟨D.block,fun z => ⟨⟨_,(D.central z).1⟩,D.central z⟩,
    fun i x e y f => D.part.chain _ _ _ e f,?_,D.balance⟩
  intro X
  obtain ⟨i,a⟩ := D.part.cover X trivial
  exact ⟨i,a,fun j b => D.part.unique j i X b a⟩

theorem template_minimum_family (n m : ℕ) (cert : Numerical n m) :
    ∃ C : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i, (C i).card = 2^n / n.choose (n/2) +
        if i.val < 2^n % n.choose (n/2) then 1 else 0) ∧
      (∀ i j, (C i).card ≤ (C j).card + 1) := by
  obtain ⟨C,sz,cmp,cover⟩ := cert.minimum.family
  refine ⟨C,fun i => card_pos.mp ?_,cmp,cover,sz,fun i j => ?_⟩
  · rw [sz];exact quota_pos (W_positive n) (W_bounded n) i
  rw [sz,sz]
  unfold Nu
  split <;> split <;> omega

/-- The unresolved numerical inputs in this implication are explicit.
Low dimensions can use independent finite certificates. -/
theorem remaining_suffices (small : ∀ n≤120, BalancedMin n)
    (mid : ∀ m,121≤2*m+1 → 2*m+1<2^320 → Numerical (2*m+1) m) :
    ∀ n,BalancedMin n := by
  apply reduced_odd_iff.mpr
  intro m e
  rcases le_or_gt (2*m+1) 120 with l|l
  · exact small _ l
  exact (mid m l e).minimum

end
end Furedi

