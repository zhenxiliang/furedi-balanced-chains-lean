import FBase

/-!
# Refinement of prescribed Boolean chain partitions

A bin assignment prescribes the old chain on which to place each new chain.
On that chain, use consecutive intervals in order of the new indices.
The inequalities between intervals give injectivity, and total size gives
surjectivity. Empty rows are harmless.
-/

open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
variable {n m q : ℕ} {r : Fin m → ℕ} {s : Fin q → ℕ}

namespace Partitions

theorem total (P : Partitions n m r) : ∑ i, r i = 2^n := by
  obtain ⟨f, _⟩ := P
  simpa [Cube, Fintype.card_sigma] using Fintype.card_congr f

theorem count_pos (P : Partitions n m r) : 0 < m := by
  by_contra! h
  have e := P.total
  obtain rfl : m = 0 := by omega
  exact (show (2:ℕ)^n ≠ 0 by positivity) (by simpa using e.symm)

/-- Assign every new row to an old row with sufficient space.
When the total size is exact, no space can be lost. -/
theorem split_of_le (P : Partitions n m r) (b : Fin q → Fin m)
    (h : ∀ i, (∑ j, if b j = i then s j else 0) ≤ r i)
    (ht : ∑ j, s j = 2^n) : Partitions n q s := by
  let before (j : Fin q) := univ.filter fun k => b k = b j ∧ k < j
  let start (j : Fin q) := ∑ k ∈ before j, s k
  have with_self (j : Fin q) :
      start j + s j = ∑ k ∈ insert j (before j), s k := by
    rw [sum_insert (by simp [before]), add_comm]
  have inside (j : Fin q) : start j + s j ≤ r (b j) := by
    have bound := h (b j)
    rw [← sum_filter] at bound
    rw [with_self]
    apply le_trans _ bound
    apply sum_le_sum_of_subset
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simp
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.1⟩
  have separated {j l : Fin q} (e : b j = b l) (lt : j < l) :
      start j + s j ≤ start l := by
    rw [with_self]
    apply sum_le_sum_of_subset
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact mem_filter.mpr ⟨mem_univ _, e, lt⟩
    · obtain ⟨hu, hb, hk⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hu, hb.trans e, hk.trans lt⟩
  let atPos (j : Fin q) (x : Fin (s j)) : Fin (r (b j)) :=
    ⟨start j + x.val, (Nat.add_lt_add_left x.isLt _).trans_le (inside j)⟩
  let place : (Σ j, Fin (s j)) → (Σ i, Fin (r i)) := fun p => ⟨b p.1, atPos p.1 p.2⟩
  have inj : Function.Injective place := by
    rintro ⟨j,x⟩ ⟨l,y⟩ he
    have hb : b j = b l := congrArg Sigma.fst he
    have hxy : start j + x.val = start l + y.val :=
      congrArg (fun p : Σ i, Fin (r i) => p.2.val) he
    rcases lt_trichotomy j l with hlt | rfl | hgt
    · have := separated hb hlt
      omega
    · have e : x = y := Fin.ext (Nat.add_left_cancel hxy)
      rw [e]
    · have := separated hb.symm hgt
      omega
  have bij : Function.Bijective place := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨inj, by simp [Fintype.card_sigma, ht, P.total]⟩
  obtain ⟨f, hf⟩ := P
  refine ⟨(Equiv.ofBijective place bij).trans f, ?_⟩
  intro j x y hxy
  apply hf (b j) (a := atPos j x) (b := atPos j y)
  exact Nat.add_lt_add_left hxy _

/-- Group the requested lengths into blocks whose sums are the old lengths. -/
theorem split (P : Partitions n m r) (b : Fin q → Fin m)
    (h : ∀ i, (∑ j, if b j = i then s j else 0) = r i) : Partitions n q s := by
  apply P.split_of_le b (fun i => (h i).le)
  rw [← sum_fiberwise univ b s, ← P.total]
  exact sum_congr rfl fun i _ => (sum_filter _ _).trans (h i)

/-- Reindex a prescribed partition along any permutation of its row sizes. -/
theorem reindex (P : Partitions n m r) (e : Fin q ≃ Fin m)
    (h : ∀ j, s j = r (e j)) : Partitions n q s := by
  apply P.split e
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  simp [h]

end Partitions
end Furedi
