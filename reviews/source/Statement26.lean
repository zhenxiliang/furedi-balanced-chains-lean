import Furedi

/-! An alternative statement with no project-specific notation. A partition
is a finite *set* of distinct nonempty chains. No ordering of the chains,
rank data, feasibility predicate or numerical certificate is an input. -/

namespace Verify26
open Finset

theorem confirm (n : ℕ) :
    ∃ A : Finset (Finset (Finset (Fin n))),
      A.card = n.choose (n/2) ∧
      (∀ C ∈ A, C.Nonempty) ∧
      (∀ C ∈ A, ∀ X ∈ C, ∀ Y ∈ C, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X : Finset (Fin n), ∃! C, C ∈ A ∧ X ∈ C) ∧
      (∀ C ∈ A, ∀ D ∈ A, C.card ≤ D.card + 1) := by
  classical
  obtain ⟨B,p,c,u,_,d⟩ := Furedi.furedi n
  have inj : Function.Injective B := by
    intro i j eq
    obtain ⟨x,h⟩ := p i
    exact (u x).unique h (eq ▸ h)
  refine ⟨univ.image B,?_,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro C h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact p i
  · intro C h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact c i
  · intro X
    obtain ⟨i,x,v⟩ := u X
    refine ⟨B i,⟨mem_image_of_mem _ (mem_univ _),x⟩,?_⟩
    rintro C ⟨h,y⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact congrArg B (v j y)
  · intro C h D k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    exact d i j

#print confirm
#print axioms confirm
#print axioms Furedi.furedi
#print axioms Furedi.optimal
#print axioms Furedi.labeled
#print axioms Furedi.extend_every_matching
#print axioms Furedi.all_checks
#print axioms Furedi.Outer.Design.Middle.complete
#print axioms Furedi.Outer.Design.Panels.Map.all_panels
#print axioms Furedi.Outer.Design.Chart.high_central
#print axioms Furedi.Outer.FiniteTable.all_by_half
#print axioms Furedi.Outer.extend_by_half
#print axioms Furedi.balancedMin_le_52
#print axioms Furedi.compressed_4202
#print axioms Furedi.exact_counts_iff
#print axioms Furedi.prescribed_family
#print axioms Furedi.minimum_family
end Verify26

