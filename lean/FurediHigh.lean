import DWHigh
import GAnyCount

/-! # Exact minimum chain partitions at every sufficiently high strip height

The height, floor of half-volume / width, has no free choice. Bounds on
central binomial coefficients and integer computations inside the kernel
are enough. No table or approximation appears as a theorem hypothesis.
-/
namespace Furedi
open Finset BooleanExtensions Outer Outer.Design
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

lemma height_forces {n m L : ℕ} (e : n = 2*m+1) (b : 4203≤n)
    (bound : L^2*10^10 ≤ 7853981633*(m+1)) :
    L ≤ quotient n := by
  have a := (wallis (M:=m+1) (by omega)).1
  have c := (half_sandwich (quotient_eq n)
    (Nat.mod_lt _ (ExactFlow.width_pos n)).le e).2
  have d : (L:ℝ)^2*10^10 ≤ 7853981633*((m:ℝ)+1) := by exact_mod_cast bound
  rw [cLo,Nat.cast_succ] at a
  by_contra! y
  have z : (quotient n:ℝ)+1 ≤ L := by exact_mod_cast y
  linarith only [a,c,d,pow_le_pow_left₀ (by positivity) z 2]

theorem tall_matching (n m : ℕ) (hn : 254647909≤n) (odd : n=2*m+1)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (sub : ∀ z,z.val ⊆ (π z).val) :
    ∃ C : ↥(lev n m) → Finset (Finset (Fin n)),
      (∀ z, (C z).Nonempty ∧ z.val ∈ C z ∧ (π z).val ∈ C z) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i j, (C i).card ≤ (C j).card+1) := by
  have s := all_bases odd (by omega)
  obtain ⟨D⟩ := Chart.high_central s (height_forces odd (by omega) (by norm_num;omega)) π sub
  refine ⟨D.block,fun z => ⟨⟨_,(D.central z).1⟩,D.central z⟩,
    fun i x e y f => D.part.chain _ _ _ e f,?_,D.balance⟩
  intro X
  obtain ⟨i,a⟩ := D.part.cover X trivial
  exact ⟨i,a,fun j b => D.part.unique j i X b a⟩

theorem tall_minimum {n : ℕ} (hn : 254647909≤n) : BalancedMin n := by
  have g (m : ℕ) (e : 254647909≤2*m+1) : BalancedMin (2*m+1) :=
    Chart.high_minimum (all_bases rfl (by omega))
      (height_forces rfl (by omega) (by norm_num;omega))
  rcases show n=2*(n/2)+1 ∨ n=2*(n/2-1)+2 by omega with f|f
  · exact f.symm ▸ g _ (by omega : 254647909≤2*(n/2)+1)
  exact f.symm ▸ (g _ (by omega : 254647909≤2*(n/2-1)+1)).even

theorem tall_family (n : ℕ) (hn : 254647909≤n) :
    ∃ C : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i, (C i).card = 2^n / n.choose (n/2) +
        if i.val < 2^n % n.choose (n/2) then 1 else 0) ∧
      (∀ i j, (C i).card ≤ (C j).card + 1) := by
  obtain ⟨C,sz,cmp,cover⟩ := (tall_minimum hn).family
  refine ⟨C,fun i => card_pos.mp ((sz i).symm ▸ quota_pos (W_positive n) (W_bounded n) i),
    cmp,cover,sz,fun i j => ?_⟩
  rw [sz,sz]
  exact quota_diff n (W n) i j

end
end Furedi

