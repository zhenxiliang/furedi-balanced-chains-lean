import FurediHigh
import PBlocks

/-! Independent of the orbit tables and the discrete middle leaves. -/
namespace Furedi
open Finset BooleanExtensions Outer Outer.Design
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

lemma from_height400 {n m : ℕ} (odd : n=2*m+1) (hn : 407437≤n)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (sub : ∀ z,z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  have b : 4203≤n := by omega
  have s := dimensions odd b
  have d := all_bases odd b
  have u : 400 ≤ quotient n := height_forces odd b (by norm_num;omega)
  rcases le_or_gt (quotient n) 9999 with a|a
  · exact Panels.Map.all_panels s d u a π sub
  exact Chart.high_central d a π sub

theorem middle_matching (n m : ℕ) (hn : 407437≤n) (odd : n=2*m+1)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (sub : ∀ z,z.val ⊆ (π z).val) :
    ∃ C : ↥(lev n m) → Finset (Finset (Fin n)),
      (∀ z, (C z).Nonempty ∧ z.val ∈ C z ∧ (π z).val ∈ C z) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i j, (C i).card ≤ (C j).card+1) := by
  obtain ⟨D⟩ := from_height400 odd hn π sub
  refine ⟨D.block,fun z => ⟨⟨_,(D.central z).1⟩,D.central z⟩,
    fun i x e y f => D.part.chain _ _ _ e f,?_,D.balance⟩
  intro X
  obtain ⟨i,a⟩ := D.part.cover X trivial
  exact ⟨i,a,fun j b => D.part.unique j i X b a⟩

theorem middle_minimum {n : ℕ} (hn : 407437≤n) : BalancedMin n := by
  have g (m : ℕ) (e : 407437≤2*m+1) : BalancedMin (2*m+1) := by
    obtain ⟨π,hπ⟩ := Inner.central_matching (rfl:2*m+1=2*m+1)
    obtain ⟨C⟩ := from_height400 rfl e π hπ
    exact C.balanced rfl
  rcases show n=2*(n/2)+1 ∨ n=2*(n/2-1)+2 by omega with f|f
  · exact f.symm ▸ g _ (by omega : 407437≤2*(n/2)+1)
  exact f.symm ▸ (g _ (by omega : 407437≤2*(n/2-1)+1)).even

theorem middle_family (n : ℕ) (hn : 407437≤n) :
    ∃ C : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i, (C i).card = 2^n / n.choose (n/2) +
        if i.val < 2^n % n.choose (n/2) then 1 else 0) ∧
      (∀ i j, (C i).card ≤ (C j).card + 1) := by
  obtain ⟨C,sz,cmp,cover⟩ := (middle_minimum hn).family
  refine ⟨C,fun i => card_pos.mp ((sz i).symm ▸ quota_pos (W_positive n) (W_bounded n) i),
    cmp,cover,sz,fun i j => ?_⟩
  rw [sz,sz]
  exact quota_diff n (W n) i j

end
end Furedi

