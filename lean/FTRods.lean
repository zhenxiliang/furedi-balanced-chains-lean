import FTRecover
import FTGrid

/-! A canonical collection of rods and its exact counts after shortening.
An exceptional shortened length in long mode avoids a one-site filler.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {K k d : ℕ} {s : Stock}

abbrev Rod (n q : ℕ) := Σ r : Fin (q+1), Fin (diff n r.val)
def birth (n q : ℕ) (i : Rod n q) := i.1.val

lemma birth_le (i : Rod n q) : birth n q i ≤ q := Nat.le_of_lt_succ i.1.isLt

lemma sum_birth (n q : ℕ) (f : ℕ → ℕ) :
    ∑ i : Rod n q, f (birth n q i) = ∑ r ∈ range (q+1), diff n r * f r := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  simp only [birth,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

lemma born_exact (n : ℕ) (hr : r ≤ q) :
    (∑ i : Rod n q, if birth n q i = r then 1 else 0) = diff n r := by
  rw [sum_birth n q (fun j => if j=r then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos (mem_range.mpr (Nat.lt_succ_of_le hr))]

lemma born_by (hq : q ≤ n/2) (hr : r ≤ q) :
    (∑ i : Rod n q, if birth n q i ≤ r then 1 else 0) = n.choose r := by
  induction r with
  | zero => simpa using born_exact n (Nat.zero_le q)
  | succ r ih =>
    have e (i : Rod n q) : (if birth n q i ≤ r+1 then 1 else 0 : ℕ) =
        (if birth n q i ≤ r then 1 else 0) + (if birth n q i = r+1 then 1 else 0) := by
      split_ifs <;> omega
    rw [sum_congr rfl (fun i _ => e i),sum_add_distrib,ih (by omega),born_exact n hr,diff_succ]
    have := Nat.choose_le_succ_of_lt_half_left (n:=n) (r:=r) (by omega)
    omega

theorem inventory (hq : q ≤ n/2) : Inventory n q (birth n q) where
  mid := hq
  born := birth_le
  count r hr := by
    unfold Live
    rw [Fintype.card_subtype,card_filter]
    exact born_by hq hr

def keep (K : ℕ) (long : Bool) (v : ℕ) : ℕ :=
  if v ≤ K then v else if long && v == K+1 then K-1 else K

def retained (K : ℕ) (long : Bool) (i : Rod n q) := keep K long (q+1-birth n q i)

lemma keep_range (hK : 2 ≤ K) (long : Bool) {v : ℕ} (hv : 1 ≤ v) :
    1 ≤ keep K long v ∧ keep K long v ≤ K ∧ keep K long v ≤ v := by
  unfold keep
  split_ifs <;> omega

lemma retained_range (hK : 2 ≤ K) (long : Bool) (i : Rod n q) :
    1 ≤ retained K long i ∧ retained K long i ≤ K ∧ retained K long i ≤ q+1-birth n q i :=
  keep_range hK long (by have := birth_le i;omega)

private lemma retained_indicator (i : Rod n q) (long : Bool) (hK : K+2 ≤ q)
    (a : 1 ≤ k) (c : k ≤ K) :
    (if retained K long i = k then 1 else 0 : ℕ) =
      (if birth n q i = q+1-k then 1 else 0) +
      if k = K then (if birth n q i ≤ q-K-long.toNat then 1 else 0)
      else if long && k+1 == K then (if birth n q i = q-K then 1 else 0) else 0 := by
  have := birth_le i
  cases long <;> simp only [retained,keep,Bool.false_and,Bool.true_and,
    Bool.false_eq_true,if_false,beq_iff_eq,Bool.toNat_false,Bool.toNat_true]
    <;> split_ifs <;> omega

theorem retained_count (hq : q ≤ n/2) (hK : K+2 ≤ q) (long : Bool)
    (a : 1 ≤ k) (c : k ≤ K) :
    (∑ i : Rod n q, if retained K long i = k then 1 else 0) = source n q K long k := by
  rw [sum_congr rfl (fun i _ => retained_indicator i long hK a c),
    sum_add_distrib,born_exact n (by omega),source]
  by_cases h : k=K
  · simp only [h,if_true,born_by hq (show q-K-long.toNat ≤ q by omega),chooseFast_eq]
  by_cases e : (long && k+1 == K) = true
  · simp only [if_neg h,if_pos e,born_exact n (show q-K ≤ q by omega)]
  simp only [if_neg h,if_neg e,sum_const_zero]

namespace Header
variable (z : Header n m q h K d long style)
include z

lemma mid : q ≤ n/2 := by have := z.odd;have := z.cut;omega

lemma pad : Nonempty (Virtual (birth n q) q long style d) := by
  have e : Fintype.card (Fin d) ≤ Fintype.card (Live (birth n q) (q-5)) := by
    rw [Fintype.card_fin,(inventory z.mid).count _ (Nat.sub_le _ _)]
    exact z.space
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
  exact ⟨⟨f,by have := z.dim;have := z.low;omega,z.empty⟩⟩

end Header

end Furedi.Outer.FiniteTable
