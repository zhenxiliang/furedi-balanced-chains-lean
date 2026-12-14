import HGBook

/-! Exact cumulative counts on the original-length and target-length axes. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def trailing (n q i : ℕ) := if i ≤ q then n.choose (q-i) else 0
def before (f : ℕ → ℕ) (i : ℕ) := ∑ t ∈ range i, f t

def psi (n q h X : ℕ) (long : Bool) (i : ℕ) : ℤ :=
  (before (mainSize n q h X long) (i+1):ℤ) - before (rods n q) (i+1)

@[simp] lemma before_zero (f : ℕ → ℕ) : before f 0 = 0 := sum_range_zero f

lemma before_step (f : ℕ → ℕ) (i : ℕ) : before f (i+1) = before f i + f i :=
  sum_range_succ _ _

lemma before_mono (f : ℕ → ℕ) : Monotone (before f) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

lemma before_plus (f g : ℕ → ℕ) (i : ℕ) :
    before (fun t => f t + g t) i = before f i + before g i := sum_add_distrib

lemma before_shift {f : ℕ → ℕ} (hf : f 0 = 0) (a i : ℕ) :
    before (fun j => f (j-a)) i = before f (i-a) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [before_step,ih]
    by_cases e : i < a
    · rw [Nat.sub_eq_zero_of_le e.le,Nat.sub_eq_zero_of_le e,before_zero,hf,add_zero]
    rw [show i+1-a = i-a+1 by omega,before_step]

@[simp] lemma rods_zero (n q : ℕ) : rods n q 0 = 0 := by simp [rods]

lemma rods_end (n : ℕ) (hi : q+1 < i) : rods n q i = 0 := by
  rw [rods,if_neg (by omega)]

lemma rods_rec (hq : q ≤ n/2) (i : ℕ) :
    rods n q (i+1) + trailing n q (i+1) = trailing n q i := by
  rcases lt_trichotomy i q with a|rfl|a
  · have b := Nat.choose_le_succ_of_lt_half_left (n:=n) (r:=q-(i+1)) (by omega)
    rw [show q-(i+1)+1=q-i by omega] at b
    rw [rods,if_pos (by omega),if_neg (by omega),trailing,trailing,
      if_pos (by omega),if_pos a.le,show q+1-(i+1) = q-i by omega,Nat.sub_add_cancel b]
  · simp [rods,trailing]
  rw [rods_end n (by omega),trailing,trailing,if_neg (by omega),if_neg (by omega),add_zero]

lemma rods_prefix (hq : q ≤ n/2) (i : ℕ) :
    before (rods n q) (i+1) + trailing n q i = n.choose q := by
  induction i with
  | zero => simp [before,trailing]
  | succ i ih => rw [before_step _ (i+1),add_assoc,rods_rec hq,ih]

lemma rods_total (hq : q ≤ n/2) : before (rods n q) (q+2) = n.choose q := by
  simpa [trailing] using rods_prefix hq (q+1)

namespace Base
variable (D : Base n m q h X long)
include D

lemma main_start : mainSize n q h X long 0 = 0 := by
  simp [mainSize,(D.parts_zero (Nat.zero_le 1)).1,(D.parts_zero (Nat.zero_le 1)).2]

lemma main_one : mainSize n q h X long 1 = firstCount n q := by
  rw [mainSize,if_pos rfl,(D.parts_zero (by omega)).1,(D.parts_zero (by omega)).2]
  omega

lemma main_end (hi : h+2 ≤ i) : mainSize n q h X long i = 0 := by
  have e : long.toNat ≤ 1 := by cases long <;> decide
  rw [mainSize,if_neg (by omega),(D.parts_end (by omega)).1,(D.parts_end (by omega)).2]

lemma main_prefix (hi : 0 < i) :
    before (mainSize n q h X long) (i+1) =
      firstCount n q + pairBefore n q h X i +
        (mainBefore n q h (i+1-2*long.toNat) - pairBefore n q h X (i+1-2*long.toNat)) := by
  unfold mainSize
  rw [before_plus,before_plus,before_shift (D.parts_zero (Nat.zero_le 1)).1,
    before_shift (D.parts_zero (Nat.zero_le 1)).2,Nat.add_sub_cancel]
  unfold before
  rw [D.pair_sum,D.fixed_sum,sum_ite_eq',if_pos (mem_range.mpr (by omega))]

lemma main_full (hi : h+1 ≤ i) : before (mainSize n q h X long) (i+1) = n.choose q := by
  have a : long.toNat ≤ 1 := by cases long <;> decide
  rw [D.main_prefix (by omega),D.pair_end (by omega),D.before_end (by omega),D.pair_end (by omega)]
  have := D.first_eq
  have : mixedPairs n q X ≤ n.choose (q-1) := min_le_left _ _
  omega

lemma main_total_len : before (mainSize n q h X long) (h+2) = n.choose q := D.main_full le_rfl

lemma psi_zero : psi n q h X long 0 = 0 := by simp [psi,before,D.main_start]

lemma psi_one : psi n q h X long 1 = 0 := by
  simp [psi,before,sum_range_succ,D.main_start,D.main_one,D.rods_one]

lemma psi_formula (hi : 0 < i) :
    psi n q h X long i =
      (trailing n q i:ℤ) + pairBefore n q h X i +
        (mainBefore n q h (i+1-2*long.toNat):ℤ) - pairBefore n q h X (i+1-2*long.toNat) -
        n.choose (q-1) := by
  rw [psi,D.main_prefix hi]
  have a := rods_prefix D.q_mid i
  have b := D.first_eq
  have c : pairBefore n q h X (i+1-2*long.toNat) ≤ mainBefore n q h (i+1-2*long.toNat) := by
    rw [← D.pair_sum,← D.picked_sum]
    exact sum_le_sum (fun _ _ => D.pair_le _)
  omega

lemma psi_end (hi : h+1 ≤ i) : psi n q h X long i = trailing n q i := by
  rw [psi,D.main_full hi]
  have := rods_prefix D.q_mid i
  omega

lemma psi_step (i : ℕ) : psi n q h X long (i+1) + rods n q (i+1) =
    psi n q h X long i + D.book.targets (i+1) := by
  rw [D.targets,psi,psi,before_step _ (i+1),before_step _ (i+1)]
  omega

end Base

end Furedi.Outer.Design
