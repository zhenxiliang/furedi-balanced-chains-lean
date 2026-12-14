import GEquitable
import GFiniteCert
import GSplitPairs
import GDominance

/-!
# Equitable decompositions for every feasible chain count

No hypothesis of divisibility. The positions of the longer rows are prescribed.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi

variable {n m : ℕ} {s : Fin m → ℕ}

theorem Admissible.bounds (h : Admissible n s) : W n ≤ m ∧ m ≤ 2^n := by
  obtain ⟨T,_,cnt⟩ := h.table
  let j : Fin (n+1) := ⟨n/2,by omega⟩
  constructor
  · change n.choose j.val ≤ _
    rw [←cnt j]
    simpa only [Fintype.card_fin] using card_le_univ (univ.filter fun i => j ∈ T i)
  have e := sum_le_sum (s:=univ) (f:=fun _ => 1) (g:=s) (fun i _ => h.1 i)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,h.2.1] using e

/-- Every feasible number of chains, with all row sizes prescribed by division. -/
theorem all_chain_counts (hn : 2^320 ≤ n) (lo : W n ≤ m) (hi : m ≤ 2^n) :
    Partitions n m (quota (2^n) m) := by
  by_cases h : 2*m ≤ 2^n
  · exact quota_below_half hn lo h
  have hm := (W_positive n).trans_le lo
  have hq : 2^n / m = 1 := Nat.div_eq_of_lt_le (by simpa) (by omega)
  exact partitions_le_two (fun i => by unfold quota; rw [hq]; split <;> omega)
    (quota_sum (2^n) m hm)

/-- An arbitrary ordering of the two sizes is allowed. -/
theorem prescribed_equitable (hn : 2^320 ≤ n) (lo : W n ≤ m)
    (pos : ∀ i, 0 < s i) (total : ∑ i, s i = 2^n) (diff : ∀ i j, s i ≤ s j + 1) :
    Partitions n m s := by
  have hi : m ≤ 2^n := by
    have e := sum_le_sum (s:=univ) (f:=fun _ => 1) (g:=s) (fun i _ => pos i)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,total] using e
  exact quota_reindex ((W_positive n).trans_le lo) total diff (all_chain_counts hn lo hi)

theorem equitable_iff (hn : 2^320 ≤ n) (pos : ∀ i, 0 < s i)
    (diff : ∀ i j, s i ≤ s j + 1) :
    Partitions n m s ↔ Admissible n s :=
  ⟨fun p => p.necessary pos,fun h => prescribed_equitable hn h.bounds.1 pos h.2.1 diff⟩

theorem furedi_minimum (hn : 2^320 ≤ n) : BalancedMin n :=
  all_chain_counts hn le_rfl (W_bounded n)

/-- The effective statement in elementary notation. -/
theorem prescribed_family (n m : ℕ) (hn : 2^320 ≤ n) (lo : n.choose (n/2) ≤ m)
    (hi : m ≤ 2^n) :
    ∃ C : Fin m → Finset (Finset (Fin n)),
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) ∧
      (∀ i, (C i).card = 2^n / m + if i.val < 2^n % m then 1 else 0) ∧
      (∀ i j, (C i).card ≤ (C j).card + 1) := by
  obtain ⟨C,sz,ch,cov⟩ := (all_chain_counts hn lo hi).family
  have hm := (W_positive n).trans_le lo
  refine ⟨C,fun i => card_pos.mp ((sz i).symm ▸ quota_pos hm hi i),ch,cov,sz,?_⟩
  intro i j
  rw [sz,sz]
  exact quota_diff _ _ _ _

end Furedi
