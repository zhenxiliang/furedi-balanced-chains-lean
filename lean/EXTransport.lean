import EXDefs

/-!
# Finite inclusion transports

Labels can be repeated on either side. Composition uses conditional
weights at intermediate vertices, with zero flow at vertices of zero
marginal. Unit source masses and target capacities at most one imply
Hall's inequalities on the indices themselves.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
set_option maxHeartbeats 600000

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {X : α → Cube n} {Y : β → Cube n} {Z : γ → Cube n}
    {p : α → ℝ} {q : β → ℝ} {w : γ → ℝ}

structure Transport (X : α → Cube n) (Y : β → Cube n) (p : α → ℝ) (q : β → ℝ) where
  weight : α → β → ℝ
  nonneg : ∀ a b, 0 ≤ weight a b
  support : ∀ a b, weight a b ≠ 0 → X a ⊆ Y b
  row : ∀ a, ∑ b, weight a b = p a
  col : ∀ b, ∑ a, weight a b = q b

namespace Transport

lemma total (T : Transport X Y p q) : ∑ a, p a = ∑ b, q b := by
  simp_rw [← T.row,← T.col]
  rw [sum_comm]

lemma zero_row (T : Transport X Y p q) {a} (h : p a = 0) (b) : T.weight a b = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => T.nonneg a i)).mp
    ((T.row a).trans h) b (mem_univ _)

lemma zero_col (T : Transport X Y p q) {b} (h : q b = 0) (a) : T.weight a b = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => T.nonneg i b)).mp
    ((T.col b).trans h) a (mem_univ _)

/-- Concatenate any two transports through a shared marginal. -/
def comp (T : Transport X Y p q) (U : Transport Y Z q w) : Transport X Z p w where
  weight a c := ∑ b, T.weight a b * U.weight b c / q b
  nonneg a c := by
    apply sum_nonneg
    intro b _
    apply div_nonneg (mul_nonneg (T.nonneg a b) (U.nonneg b c))
    rw [← T.col]
    exact sum_nonneg fun i _ => T.nonneg i b
  support a c h := by
    obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero h
    have k := (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hb).1)
    exact (T.support a b k.1).trans (U.support b c k.2)
  row a := by
    rw [sum_comm,← T.row]
    apply sum_congr rfl
    intro b _
    rw [← sum_div,← mul_sum,U.row]
    by_cases h : q b = 0
    · rw [T.zero_col h a,zero_mul,zero_div]
    exact mul_div_cancel_right₀ _ h
  col c := by
    rw [sum_comm,← U.col]
    apply sum_congr rfl
    intro b _
    rw [← sum_div,← sum_mul,T.col]
    by_cases h : q b = 0
    · rw [U.zero_row h c,mul_zero,zero_div]
    rw [mul_comm,mul_div_cancel_right₀ _ h]

def scale (T : Transport X Y p q) (d : ℝ) (hd : 0 ≤ d) :
    Transport X Y (fun a => d * p a) (fun b => d * q b) where
  weight a b := d * T.weight a b
  nonneg a b := mul_nonneg hd (T.nonneg a b)
  support a b h := T.support a b (mul_ne_zero_iff.mp h).2
  row a := by rw [← mul_sum,T.row]
  col b := by rw [← mul_sum,T.col]

/-- Hall's criterion from the weight of the edges leaving each subset. -/
theorem matching (T : Transport X Y (fun _ => 1) q) (cap : ∀ b, q b ≤ 1) :
    ∃ f : α ↪ β, ∀ a, X a ⊆ Y (f a) := by
  let N (a : α) := univ.filter fun b => X a ⊆ Y b
  have hall (S : Finset α) : S.card ≤ (S.biUnion N).card := by
    let H := S.biUnion N
    have one (a) (ha : a ∈ S) : ∑ b ∈ H, T.weight a b = 1 := by
      apply Eq.trans _ (T.row a)
      apply sum_subset (subset_univ _)
      intro b _ hb
      by_contra hn
      exact hb (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,T.support a b hn⟩⟩)
    have at_most (b) (_ : b ∈ H) : ∑ a ∈ S, T.weight a b ≤ 1 := by
      apply le_trans _ (cap b)
      rw [← T.col b]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => T.nonneg i b)
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      (S.card:ℝ) = ∑ a ∈ S, ∑ b ∈ H, T.weight a b := by
        rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one]
      _ = ∑ b ∈ H, ∑ a ∈ S, T.weight a b := sum_comm
      _ ≤ ∑ _ ∈ H, (1:ℝ) := sum_le_sum at_most
      _ = (H.card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨⟨f,hf⟩,fun a => (mem_filter.mp (hmem a)).2⟩

theorem perfect_of_card (T : Transport X Y (fun _ => 1) q) (cap : ∀ b, q b ≤ 1)
    (hc : Fintype.card α = Fintype.card β) :
    ∃ f : α ≃ β, ∀ a, X a ⊆ Y (f a) := by
  obtain ⟨f,hf⟩ := T.matching cap
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective,hc⟩),hf⟩

theorem perfect (T : Transport X Y (fun _ => 1) (fun _ => 1)) :
    ∃ f : α ≃ β, ∀ a, X a ⊆ Y (f a) := by
  apply T.perfect_of_card (fun _ => le_rfl)
  simpa using T.total

end Transport

end Furedi.ExactFlow
