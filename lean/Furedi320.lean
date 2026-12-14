import GAnyCount

/-!
# Exact uniform decompositions from dimension 2^320 onwards

The number of rows is a free integer. At the minimum it is exactly
the size of a middle rank. Lengths count vertices and ranks may be
skipped. No finite tables occur in this proof.
-/
namespace Furedi
open Finset BooleanExtensions
open scoped Classical
noncomputable section
set_option exponentiation.threshold 320

theorem minimum_family (n : ℕ) (hn : 2^320 ≤ n) :
    ∃ C : Fin (n.choose (n/2)) → Finset (Finset (Fin n)),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i, (C i).card = 2^n / n.choose (n/2) +
        if i.val < 2^n % n.choose (n/2) then 1 else 0) ∧
      (∀ i j, (C i).card ≤ (C j).card + 1) :=
  prescribed_family n (W n) hn le_rfl (W_bounded n)

theorem exact_counts_iff (n m : ℕ) (hn : 2^320 ≤ n) :
    (∃ C : Fin m → Finset (Finset (Fin n)),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i j, (C i).card ≤ (C j).card + 1)) ↔ n.choose (n/2) ≤ m ∧ m ≤ 2^n := by
  constructor
  · rintro ⟨C,pos,cmp,cov,_⟩
    choose f hf using pos
    have inj : Function.Injective f := by
      intro i j eq
      exact (cov _).unique (hf i) (eq.symm ▸ hf j)
    exact ⟨width_lower_bound C cmp (fun X => (cov X).exists),
      by simpa using Fintype.card_le_of_injective f inj⟩
  rintro ⟨l,r⟩
  obtain ⟨C,pos,cmp,cov,_,eq⟩ := prescribed_family n m hn l r
  exact ⟨C,pos,cmp,cov,eq⟩

theorem reduced_odd_iff :
    (∀ n, BalancedMin n) ↔ ∀ t : ℕ, 2*t+1 < 2^320 → BalancedMin (2*t+1) := by
  refine ⟨fun h _ _ => h _,fun h n => ?_⟩
  have odd (t) : BalancedMin (2*t+1) := by
    rcases lt_or_ge (2*t+1) (2^320) with s|s
    · exact h _ s
    exact furedi_minimum s
  rcases Nat.eq_zero_or_pos n with e|e
  · subst n
    have h : Nu 0 = fun _ => 1 := by
      funext i
      change 1 / W 0 + (if i.val < 1 % W 0 then 1 else 0) = 1
      rw [show 1 / W 0 = 1 by decide, show 1 % W 0 = 0 by decide];simp
    unfold BalancedMin
    rw [h]
    exact partitions_le_one (fun _ => le_rfl) (by simp [W])
  rcases show n = 2*((n-1)/2)+1 ∨ n = 2*((n-1)/2)+2 by omega with r|r
  · exact r.symm ▸ odd _
  exact r.symm ▸ (odd _).even
end
end Furedi
