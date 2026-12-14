import GFamily
import GSplit
import GFinite

/-!
# Equitable partitions with an arbitrary prescribed number of chains

The parameter of the numerical construction is instantiated explicitly.
The conclusions do not depend on a typeclass instance.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi

variable {n m : ℕ} {s r : Fin m → ℕ}

theorem quota_below_half (hn : 2^320 ≤ n) (low : W n ≤ m) (mass : 2*m ≤ 2^n) :
    Partitions n m (quota (2^n) m) := by
  letI : Target := ⟨fun j => max (W j) m, fun _ => le_max_left _ _⟩
  have hm : M n = m := max_eq_right low
  have h : Partitions n (M n) (quota (2^n) (M n)) :=
    exact_uniform n hn (by rw [hm]; exact mass)
  rwa [hm] at h

theorem quota_shape {v : ℕ} (hm : 0 < m) (total : ∑ i, s i = v)
    (diff : ∀ i j, s i ≤ s j + 1) (i : Fin m) :
    s i = v/m + if v/m < s i then 1 else 0 := by
  have lo := Nat.mul_div_le v m
  have hi := Nat.lt_mul_div_succ v hm
  have low : v / m ≤ s i := by
    by_contra! h
    have bad := Finset.sum_lt_sum (s:=univ)
      (f:=s) (g:=fun _ => v/m) (fun j _ => (diff j i).trans h)
      ⟨i,mem_univ _,h⟩
    rw [total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bad
    exact (not_lt.mpr lo) bad
  have high : s i ≤ v / m + 1 := by
    by_contra! h
    have bad := Finset.sum_le_sum (s:=univ)
      (f:=fun _ => v/m+1) (g:=s) (fun j _ => by have a := diff i j; dsimp; omega)
    rw [total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bad
    exact (not_lt.mpr bad) hi
  split <;> omega

theorem quota_reindex (hm : 0 < m) (total : ∑ i, s i = 2^n)
    (diff : ∀ i j, s i ≤ s j + 1) (p : Partitions n m (quota (2^n) m)) :
    Partitions n m s := by
  have shape := quota_shape hm total diff
  have cnt : Fintype.card {i // 2^n/m < s i} = 2^n % m := by
    rw [Fintype.card_subtype,card_filter]
    have eq := (sum_congr (s₁:=univ) rfl (fun i _ => shape i)).symm.trans total
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at eq
    have := Nat.mod_add_div (2^n) m
    omega
  obtain ⟨e,he⟩ := Routed.align (fun i => 2^n/m < s i)
    (fun i : Fin m => i.val < 2^n % m) rfl
    (cnt.trans (Routed.initial_card (Nat.mod_lt _ hm).le).symm)
  apply p.reindex e
  intro i
  simpa only [quota,he] using shape i

theorem quota_pos (hm : 0 < m) (hv : m ≤ 2^n) (i : Fin m) :
    0 < quota (2^n) m i :=
  Nat.lt_of_lt_of_le ((Nat.one_le_div_iff hm).mpr hv) (Nat.le_add_right _ _)

theorem quota_diff (n m : ℕ) (i j : Fin m) :
    quota (2^n) m i ≤ quota (2^n) m j + 1 := by unfold quota; split_ifs <;> omega

end Furedi
