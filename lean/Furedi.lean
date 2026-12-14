import FullAssemble
import MIAll
import FurediMedium
import FurediTemplate

/-!
# Füredi's uniform minimum chain partition problem in all dimensions

The entry points below quantify over arbitrary finite dimensions.
Nothing about probability, transport, certificates, or an external
solver occurs in the assumptions. Lengths are numbers of vertices.
The inclusion order permits jumps. The final theorem additionally
specifies the inclusion matching of the middle two levels in odd
dimension from 53 on.
-/
namespace Furedi
open Finset BooleanExtensions Outer Outer.Design
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

theorem all_checks : StripChecks :=
  ⟨Middle.complete,Panels.Map.all_panels⟩

theorem exact_minimum (n : ℕ) : BalancedMin n :=
  all_from_strips all_checks n

/-- The literal all-dimensional statement with the exact quotient and
remainder convention. Rows are numbered from zero. -/
theorem furedi (n : ℕ) :
    ∃ C : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i, (C i).card = 2^n / n.choose (n/2) +
        if i.val < 2^n % n.choose (n/2) then 1 else 0) ∧
      (∀ i j, (C i).card ≤ (C j).card + 1) :=
  raw_family (exact_minimum n)

/-- Explicit optimality, even with overlapping or empty sets in the
comparison family. -/
theorem optimal (n : ℕ) :
    (∃ C : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧ (∀ i j, (C i).card ≤ (C j).card + 1)) ∧
    (∀ k : ℕ, ∀ C : Fin k → Finset (Finset (Fin n)),
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) →
      (∀ X, ∃ i, X ∈ C i) → n.choose (n/2) ≤ k) := by
  obtain ⟨C,pos,cmp,cov,_,bal⟩ := furedi n
  exact ⟨⟨C,pos,cmp,cov,bal⟩,fun _ => width_lower_bound⟩

/-- The balanced lengths can be indexed in any prescribed order. -/
theorem labeled (n : ℕ) (s : Fin (n.choose (n/2)) → ℕ)
    (total : ∑ i,s i = 2^n) (balanced : ∀ i j,s i ≤ s j+1) :
    ∃ C : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ i,(C i).Nonempty ∧ (C i).card = s i) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) :=
  width_labels (exact_minimum n) s total balanced

/-- The central matching is specified first. The family is indexed
by its intersection with the lower of the two middle levels. -/
theorem extend_every_matching (n m : ℕ) (lo : 53 ≤ n) (odd : n = 2*m+1)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (sub : ∀ z, z.val ⊆ (π z).val) :
    ∃ C : ↥(lev n m) → Finset (Finset (Fin n)),
      (∀ z, (C z).Nonempty ∧ z.val ∈ C z ∧ (π z).val ∈ C z) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i j, (C i).card ≤ (C j).card+1) := by
  obtain ⟨D⟩ := central_from_53 all_checks lo odd π sub
  refine ⟨D.block,fun z => ⟨⟨_,(D.central z).1⟩,D.central z⟩,
    fun i x e y f => D.part.chain _ _ _ e f,?_,D.balance⟩
  intro X
  obtain ⟨i,a⟩ := D.part.cover X trivial
  exact ⟨i,a,fun j b => D.part.unique j i X b a⟩

end
end Furedi

