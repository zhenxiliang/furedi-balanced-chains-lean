import RWBand

/-!
# Prefix sums without repeated traversals

Store a list of nonnegative charges as a polynomial evaluated at a
large integer base. A separate check on the total rules out carries.
Reduction modulo the k-th power keeps only indices below k. A second
reduction modulo base minus one sums their charges exactly.
-/
namespace Furedi.Outer.Design.Middle
open Finset
set_option maxHeartbeats 1000000

structure Digits where
  value : ℕ
  total : ℕ
  deriving Repr

namespace Digits

def base : ℕ := 2^64

def pack {α : Type} (xs : List α) (key charge : α → ℕ) : Digits :=
  ⟨(xs.map fun x => charge x * base^(key x)).sum,(xs.map charge).sum⟩

def valid (p : Digits) := decide (p.total < base-1)

def prior (p : Digits) (k : ℕ) := p.value % (base^k) % (base-1)

def atKey (p : Digits) (k : ℕ) := p.prior (k+1) - p.prior k

variable {α : Type} {xs : List α} {key charge : α → ℕ}

lemma sum_mod {f g : α → ℕ} {m : ℕ}
    (h : ∀ x, f x ≡ g x [MOD m]) : (xs.map f).sum ≡ (xs.map g).sum [MOD m] := by
  induction xs with
  | nil => exact Nat.ModEq.rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact (h x).add ih

lemma prior_eq (ok : (pack xs key charge).valid) (k : ℕ) :
    (pack xs key charge).prior k =
      (xs.map fun x => if key x < k then charge x else 0).sum := by
  have good : (xs.map charge).sum < base-1 := of_decide_eq_true ok
  have hp : 0 < base := by decide
  let f := fun x => if key x < k then charge x else 0
  let g := fun x => f x * base^(key x)
  have hm : (pack xs key charge).value ≡ (xs.map g).sum [MOD base^k] := by
    apply sum_mod
    intro x
    by_cases he : key x < k
    · simp only [g,f,if_pos he]
      exact Nat.ModEq.rfl
    simp only [g,f,if_neg he,zero_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.pow_dvd_pow base (by omega)) _)
  have hl : (xs.map f).sum < base-1 := by
    refine lt_of_le_of_lt (List.sum_le_sum ?_) good
    intro x _
    unfold f
    split <;> omega
  have hb : (xs.map g).sum < base^k := by
    cases k with
    | zero => simp [g,f]
    | succ k =>
      calc
        _ ≤ (xs.map (fun x => f x * base^k)).sum := by
          apply List.sum_le_sum
          intro x _
          by_cases he : key x < k+1
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))
          simp [g,f,he]
        _ = (xs.map f).sum * base^k := List.sum_map_mul_right _ _ _
        _ < base * base^k := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp _)
        _ = _ := (pow_succ' _ _).symm
  have hx : base ≡ 1 [MOD base-1] := by
    unfold Nat.ModEq
    decide
  have ht : (xs.map g).sum ≡ (xs.map f).sum [MOD base-1] := by
    apply sum_mod
    intro x
    simpa only [one_pow,mul_one] using (hx.pow (key x)).mul_left (f x)
  unfold Nat.ModEq at hm ht
  rw [Nat.mod_eq_of_lt hb] at hm
  rw [Nat.mod_eq_of_lt hl] at ht
  rw [prior,hm]
  exact ht

lemma key_eq (ok : (pack xs key charge).valid) (k : ℕ) :
    (pack xs key charge).atKey k =
      (xs.map fun x => if key x = k then charge x else 0).sum := by
  rw [atKey,prior_eq ok,prior_eq ok]
  have h (x : α) : (if key x < k+1 then charge x else 0) =
      (if key x = k then charge x else 0) + (if key x < k then charge x else 0) := by
    split_ifs <;> omega
  simp_rw [h]
  rw [List.sum_map_add,Nat.add_sub_cancel]

end Digits
end Furedi.Outer.Design.Middle
