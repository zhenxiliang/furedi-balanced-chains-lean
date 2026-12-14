import GFiniteStep

/-!
# Exact verification of both marginals by base expansion

If the total mass is smaller than B there is no carry. A single integer
whose powers of B are indexed by the colours then determines every
marginal. This is a deterministic equality test, with no hashing.
-/
open Finset
namespace Furedi.Transport
namespace Radix
variable {α β : Type} {A : Finset β} {w f : β → ℕ} {b : ℕ}

lemma lower (A : Finset β) (f w : β → ℕ) (b : ℕ) :
    ∑ a ∈ A, w a * b ^ f a =
      (∑ a ∈ A.filter (fun a => f a = 0), w a) +
      b * ∑ a ∈ A.filter (fun a => 0 < f a), w a * b ^ (f a - 1) := by
  rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  cases f a with
  | zero => simp
  | succ n => simp [pow_succ]; ring

lemma digit (hb : 0 < b) (hm : ∑ a ∈ A, w a < b) (i : ℕ) :
    (∑ a ∈ A, w a * b ^ f a) / b ^ i % b = ∑ a ∈ A.filter (fun a => f a = i), w a := by
  induction i generalizing A f with
  | zero =>
    rw [lower,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) hm
  | succ i ih =>
    rw [lower,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb]
    have h0 : (∑ a ∈ A.filter (fun a => f a = 0), w a) < b :=
      lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) hm
    have h1 : (∑ a ∈ A.filter (fun a => 0 < f a), w a) < b :=
      lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset _ _)) hm
    rw [Nat.div_eq_of_lt h0,zero_add,ih (f := fun a => f a - 1) h1]
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [mem_filter]
    rw [and_assoc]
    exact and_congr_right fun _ => by omega

lemma marginal [Fintype α] (c : α → ℕ) (hb : Fintype.card α < b)
    (hs : ∑ a ∈ A, w a < b)
    (he : ∑ a ∈ A, w a * b ^ f a = ∑ x, b ^ c x) :
    Marginal c A f w := by
  intro i
  have hpos : 0 < b := (Nat.zero_le _).trans_lt hb
  have hu : (∑ _ : α, (1:ℕ)) < b := by simpa using hb
  rw [← digit (f:=f) hpos hs,he]
  simpa [cell] using digit (f:=c) hpos hu i

end Radix
end Furedi.Transport
