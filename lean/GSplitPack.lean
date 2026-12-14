import GSplit

/-!
# Sufficient numerical conditions for splitting prescribed chains

Greedy placement processes the longest rows first. The test for a row of
length k may use any weights on the earlier rows and capacities on the
old rows. In particular we can either count raw lengths or round up to
multiples of k. The test may vary from one length to the next.
-/

open Finset
open scoped Classical
noncomputable section
namespace Furedi
variable {n m q : ℕ} {r : Fin m → ℕ} {s : Fin q → ℕ}

namespace Packing

/-- All rows of length at least the current length, including the current one. -/
def large (s : Fin q → ℕ) (k : ℕ) : Finset (Fin q) := univ.filter fun j => k ≤ s j

/-- Weight thresholds that guarantee space for one additional row of length k. -/
def Fits (r : Fin m → ℕ) (s : Fin q → ℕ) (k : ℕ) : Prop :=
  ∃ (w : Fin q → ℕ) (c : Fin m → ℕ) (v : ℕ),
    (∑ j ∈ large s k, w j) < (∑ i, c i) + v ∧
    (∀ j, s j = k → v ≤ w j) ∧
    (∀ i (A : Finset (Fin q)), (∑ j ∈ A, w j) < c i → (∑ j ∈ A, s j) + k ≤ r i)

private theorem put_one (hm : 0 < m) (h : ∀ j, 0 < s j → Fits r s (s j))
    (A : Finset (Fin q)) (b : Fin q → Fin m) {j : Fin q} (hj : j ∈ A)
    (hmin : ∀ l ∈ A, s j ≤ s l)
    (hb : ∀ i, (∑ l ∈ (A.erase j).filter (fun l => b l = i), s l) ≤ r i) :
    ∃ i, (∑ l ∈ (A.erase j).filter (fun l => b l = i), s l) + s j ≤ r i := by
  by_cases hz : s j = 0
  · exact ⟨⟨0, hm⟩, by rw [hz, add_zero]; exact hb _⟩
  obtain ⟨w, c, v, bound, val, valid⟩ := h j (Nat.pos_of_ne_zero hz)
  have sub : A ⊆ large s (s j) :=
    fun l hl => mem_filter.mpr ⟨mem_univ _, hmin l hl⟩
  have lt := lt_of_le_of_lt (sum_le_sum_of_subset (f := w) sub) bound
  rw [← sum_erase_add A w hj] at lt
  have hsmall : (∑ l ∈ A.erase j, w l) < ∑ i, c i := by
    have := val j rfl
    omega
  rw [← sum_fiberwise (A.erase j) b w] at hsmall
  obtain ⟨i, _, hi⟩ := exists_lt_of_sum_lt hsmall
  exact ⟨i, valid i _ hi⟩

/-- Existence of a packing by decreasing length, with arbitrary ties. -/
theorem greedy (hm : 0 < m) (h : ∀ j, 0 < s j → Fits r s (s j)) (A : Finset (Fin q)) :
    ∃ b : Fin q → Fin m, ∀ i, (∑ l ∈ A.filter (fun l => b l = i), s l) ≤ r i := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hn : A.Nonempty
    · obtain ⟨j, hj, hmin⟩ := exists_min_image A s hn
      obtain ⟨b, hb⟩ := ih _ (erase_ssubset hj)
      obtain ⟨i, hi⟩ := put_one hm h A b hj hmin hb
      refine ⟨Function.update b j i, ?_⟩
      intro d
      rw [sum_filter, ← sum_erase_add _ _ hj, Function.update_self]
      have e : (∑ l ∈ A.erase j, if Function.update b j i l = d then s l else 0)
          = ∑ l ∈ (A.erase j).filter (fun l => b l = d), s l := by
        rw [sum_filter]
        exact sum_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
      rw [e]
      by_cases hd : i = d
      · subst d
        simpa using hi
      · rw [if_neg hd, add_zero]
        exact hb _
    · exact ⟨fun _ => ⟨0, hm⟩, fun i => by simp [not_nonempty_iff_eq_empty.mp hn]⟩

/-- A length-k row fits if the raw volume leaves more than k-1 units in
some bin, after the other rows of length at least k have been placed. -/
theorem fits_volume {k : ℕ}
    (h : (∑ j ∈ large s k, s j) < (∑ i, (r i + 1 - k)) + k) : Fits r s k := by
  refine ⟨s, fun i => r i + 1 - k, k, h, fun _ e => e.ge, ?_⟩
  intro i A hi
  dsimp only at hi
  omega

/-- The cost of a row in units of k, rounded up. -/
def units (k a : ℕ) : ℕ := (a + k - 1) / k

lemma units_mul {k : ℕ} (hk : 0 < k) (a : ℕ) : a ≤ units k a * k := by
  have e := Nat.div_le_iff_le_mul hk |>.mp (le_refl (units k a))
  omega

lemma units_of_dvd {k a : ℕ} (hk : 0 < k) (h : k ∣ a) : units k a * k = a := by
  have le : units k a ≤ a / k := by
    rw [units, Nat.div_le_iff_le_mul hk, Nat.div_mul_cancel h]
  exact le_antisymm ((Nat.mul_le_mul_right k le).trans (Nat.div_mul_le_self a k))
    (units_mul hk a)

lemma units_self {k : ℕ} (hk : 0 < k) : units k k = 1 := by
  unfold units
  apply le_antisymm
  · rw [Nat.div_le_iff_le_mul hk, one_mul]
  · rw [Nat.le_div_iff_mul_le hk, one_mul]
    omega

/-- Counting in units of k is exact on rows divisible by k. -/
theorem fits_units {k : ℕ} (hk : 0 < k)
    (h : (∑ j ∈ large s k, units k (s j)) ≤ ∑ i, r i / k) : Fits r s k := by
  refine ⟨fun j => units k (s j), fun i => r i / k, 1, Nat.lt_succ_of_le h, ?_, ?_⟩
  · intro j hj
    simp only [hj, units_self hk, le_refl]
  intro i A hi
  have e : (∑ j ∈ A, s j) ≤ (∑ j ∈ A, units k (s j)) * k := by
    rw [sum_mul]
    exact sum_le_sum fun j _ => units_mul hk (s j)
  apply le_trans (Nat.add_le_add_right e k)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_of_le_div _ _ _ hi

end Packing

namespace Partitions
open Packing

/-- Different length classes may use different tests. Only lengths two
and larger need checking, as singletons can fill all the remaining space. -/
theorem split_greedy (P : Partitions n m r) (ht : ∑ j, s j = 2^n)
    (h : ∀ j, 2 ≤ s j → Fits r s (s j)) : Partitions n q s := by
  have test (j : Fin q) (hj : 0 < s j) : Fits r s (s j) := by
    by_cases h2 : 2 ≤ s j
    · exact h j h2
    rw [show s j = 1 by omega]
    apply fits_volume
    simp only [Nat.add_sub_cancel, P.total]
    have hh := sum_le_sum_of_subset (f := s) (subset_univ (large s 1))
    omega
  obtain ⟨b, hb⟩ := greedy P.count_pos test univ
  exact P.split_of_le b (fun i => by rw [← sum_filter]; exact hb i) ht

theorem split_units (P : Partitions n m r) (ht : ∑ j, s j = 2^n)
    (h : ∀ j, 2 ≤ s j →
      (∑ l ∈ large s (s j), units (s j) (s l)) ≤ ∑ i, r i / s j) :
    Partitions n q s :=
  P.split_greedy ht (fun j hj => fits_units (by omega) (h j hj))

/-- A divisibility chain of requested non-singleton lengths can always be
packed when all old lengths are divisible by each of them. -/
theorem split_divisible (P : Partitions n m r) (ht : ∑ j, s j = 2^n)
    (hold : ∀ j, 2 ≤ s j → ∀ i, s j ∣ r i)
    (hnew : ∀ j, 2 ≤ s j → ∀ l, s j ≤ s l → s j ∣ s l) :
    Partitions n q s := by
  apply P.split_units ht
  intro j hj
  have hk : 0 < s j := by omega
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [sum_mul, sum_mul]
  calc
    _ = ∑ l ∈ large s (s j), s l :=
      sum_congr rfl fun l hl => units_of_dvd hk (hnew j hj l (mem_filter.mp hl).2)
    _ ≤ ∑ l, s l := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ i, r i := ht.trans P.total.symm
    _ = _ := sum_congr rfl fun i _ => (Nat.div_mul_cancel (hold j hj i)).symm

/-- At most k-1 unused positions in each of the first m-1 old chains
can be filled by the reserved singletons. No lower bound on r is needed. -/
theorem split_singletons (P : Partitions n m r) (ht : ∑ j, s j = 2^n)
    {k : ℕ} (hmax : ∀ j, s j ≤ k)
    (hones : (m - 1) * (k - 1) ≤ (univ.filter fun j => s j = 1).card) :
    Partitions n q s := by
  apply P.split_greedy ht
  intro j hj
  apply fits_volume
  have hsmall : (univ.filter fun l => s l = 1).card ≤
      ∑ l ∈ (large s (s j))ᶜ, s l := by
    calc
      _ = ∑ l ∈ univ.filter (fun l => s l = 1), s l := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl fun l hl => (mem_filter.mp hl).2.symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro l hl
        have h1 := (mem_filter.mp hl).2
        simp [large, h1, show 1 < s j by omega]
  have hfull : ∑ i, r i ≤ (∑ i, (r i + 1 - s j)) + m * (s j - 1) := by
    calc
      _ ≤ ∑ i, ((r i + 1 - s j) + (s j - 1)) :=
        sum_le_sum fun i _ => by omega
      _ = _ := by rw [sum_add_distrib]; simp
  have hreserved := (Nat.mul_le_mul_left (m-1) (Nat.sub_le_sub_right (hmax j) 1)).trans
    (hones.trans hsmall)
  have hm : m * (s j - 1) = (m - 1) * (s j - 1) + (s j - 1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel P.count_pos]
  rw [P.total, hm] at hfull
  have hsum := sum_add_sum_compl (large s (s j)) s
  omega

end Partitions
end Furedi
