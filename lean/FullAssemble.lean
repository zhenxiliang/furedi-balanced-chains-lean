import FullStrips
import XAComplete
import GFiniteAll
import PBlocks

/-!
# Complete reduction to the finite height checks

The two small-dimension certificates and the new transfer construction
meet at 53. This module keeps the hypothesis on heights visible. The
final file discharges it with the interval certificates.
-/
namespace Furedi
open Finset BooleanExtensions Outer Outer.Design
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n m : ℕ}

lemma central_from_53 (checks : StripChecks) (lo : 53 ≤ n) (odd : n=2*m+1)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (sub : ∀ z,z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) := by
  rcases le_or_gt n 4201 with e|e
  · exact extend_low lo e odd π sub
  exact by_strips checks (by omega) odd π sub

lemma all_from_strips (checks : StripChecks) : ∀ n, BalancedMin n := by
  apply balancedMin_iff_large_odd.mpr
  intro t low
  obtain ⟨π,h⟩ := Inner.central_matching (rfl : 2*t+1=2*t+1)
  obtain ⟨D⟩ := central_from_53 checks (by omega : 53≤2*t+1) rfl π h
  exact D.balanced rfl

/-- Shorter certificate of the early interval, with the whole remaining
family of high-dimensional witnesses independent of these finite tables. -/
theorem compressed_4202 (n : ℕ) (e : n≤4202) : BalancedMin n := by
  have start (t : ℕ) (hi : t≤2100) : BalancedMin (2*t+1) := by
    rcases le_or_gt t 25 with a|a
    · exact balancedMin_odd_le_51 a
    exact (extend_by_half a hi).minimum
  rcases Nat.eq_zero_or_pos n with rfl|p
  · exact balancedMin_0
  have h := start ((n-1)/2) (by omega)
  rcases show n=2*((n-1)/2)+1 ∨ n=2*((n-1)/2)+2 by omega with y|y
  · exact y.symm ▸ h
  exact y.symm ▸ h.even

/-- Rank inclusion and all pointwise multiplicities, without invoking
the internal definition of an ordered partition in the statement. -/
theorem raw_family (h : BalancedMin n) :
    ∃ C : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i, (C i).card = 2^n / n.choose (n/2) +
        if i.val < 2^n % n.choose (n/2) then 1 else 0) ∧
      (∀ i j, (C i).card ≤ (C j).card + 1) := by
  obtain ⟨C,sz,cmp,cover⟩ := h.family
  refine ⟨C,fun i => card_pos.mp ((sz i).symm ▸ quota_pos (W_positive n) (W_bounded n) i),
    cmp,cover,sz,fun i j => ?_⟩
  exact (sz i).trans_le ((quota_diff n (W n) i j).trans (Nat.add_le_add_right (sz j).ge 1))

/-- A prescribed balanced list in any order. Its width and total
alone determine how many of the entries have the larger value. -/
theorem width_labels (h : BalancedMin n) (s : Fin (n.choose (n/2)) → ℕ)
    (total : ∑ i,s i = 2^n) (balanced : ∀ i j,s i ≤ s j+1) :
    ∃ C : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ i,(C i).Nonempty ∧ (C i).card = s i) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) := by
  have w : Partitions n (W n) s :=
    quota_reindex (W_positive n) total balanced h
  obtain ⟨C,sz,cmp,cov⟩ := w.family
  refine ⟨C,fun i => ⟨card_pos.mp ?_,sz i⟩,cmp,cov⟩
  have t := quota_shape (W_positive n) total balanced i
  have p := (Nat.one_le_div_iff (W_positive n)).mpr (W_bounded n)
  exact (lt_of_lt_of_le p (Nat.le_add_right _ _)).trans_eq (t.symm.trans (sz i).symm)

end
end Furedi

