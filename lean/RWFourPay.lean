import RWHighPay
import RWDimension

/-!
# The same reserve is affordable already at height 400

At length d the combined numbers of receivers and donors are at most
(C d + d) times the multiplicity, even in the exceptional branch.
There are at most 0.46h possible lengths and C d + d ≤ 2.3h. This
sharper total lets the three pointwise margins stay unchanged.
-/
namespace Furedi.Outer.Design
open Finset Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n m q h X d i : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

namespace Reserve

lemma combined (Y : Reserve h) (n d : ℕ) (x : ℕ → ℕ) :
    Y.receivers n d + Y.donors n x d ≤ (Y.C d+d)*copies n := by
  rw [receivers,donors,add_mul]
  by_cases hp : Y.periodic n x d
  · rw [if_pos hp]
    split <;> omega
  rw [if_neg hp,if_neg (show ¬ Y.d₀ ≤ d from fun h => hp (Or.inl h))]
  have := Nat.lt_of_not_ge (show ¬ Y.C d * copies n ≤ x d from fun h => hp (Or.inr h))
  omega

lemma high_cycle400 (hh : 400 ≤ h) (hd : d ∈ (high h).lengths) :
    d ≤ (high h).C d ∧ (high h).C d % d = 1 % d ∧
    150*h ≤ 100*((high h).J+(high h).C d) ∧
    100*((high h).J+(high h).C d) ≤ 210*h ∧
    100*((high h).C d+d) ≤ 230*h ∧ (high h).C d ≤ 2*h := by
  simp only [lengths,high,mem_Icc] at hd ⊢
  have h₁ := cycle_scale (p := 13*h) (k := 10) (d:=d) (by omega) (by omega) (by omega)
  have h₂ := roundUp_bounds (13*h) (by decide : 0<10)
  have h₃ := (cycle_bounds (show 0 < roundUp (13*h) 10 by omega)
    (show 0<d by omega)).2.2
  omega

lemma high_good400 (hh : 400 ≤ h) (hq : 3*h ≤ q) : (high h).Good q := by
  have hr := roundUp_bounds (9*h) (by decide : 0 < 100)
  constructor <;> simp only [high] <;> try omega
  intro d hd
  have he := high_cycle400 hh hd
  simp only [high] at he
  omega

lemma high_sized400 (hh : 400 ≤ h) : (high h).Sized := by
  refine ⟨by simp only [high]; omega,?_,by simp only [high]; omega⟩
  exact fun d hd => (high_cycle400 hh hd).2.2.2.2.2

lemma high_count (h : ℕ) : 100*(high h).lengths.card ≤ 46*h := by
  rw [lengths,Nat.card_Icc]
  simp only [high]
  omega

lemma high_bill400 (hh : 400 ≤ h) (A : Book n m q h long M U) :
    10*(high h).bill A ≤ 11*h^2*copies n := by
  have he : 100*(high h).bill A ≤ (high h).lengths.card * (230*h*copies n) := by
    rw [bill,mul_sum]
    calc
      _ ≤ ∑ _ ∈ (high h).lengths, 230*h*copies n := by
        apply sum_le_sum
        intro d hd
        refine (Nat.mul_le_mul_left 100 ((high h).combined n d A.additions)).trans ?_
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (high_cycle400 hh hd).2.2.2.2.1
      _ = _ := by simp
  have hr := Nat.mul_le_mul_right (230*h*copies n) (high_count h)
  nlinarith only [he,hr,Nat.zero_le (h^2*copies n)]

lemma row_domain400 (hh : 400 ≤ h) (hi : 0 < (high h).reservedRows A i) :
    (6*h ≤ 100*i ∧ 100*i ≤ 8*h) ∨ (150*h ≤ 100*i ∧ 100*i ≤ 210*h) := by
  obtain ⟨d,hd,he⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hi)
  by_cases hl : (high h).I = i
  · subst i
    left
    simp only [high]
    omega
  rw [if_neg hl,zero_add] at he
  split at he
  next hx =>
    subst i
    right
    have ha := high_cycle400 hh hd
    unfold donorLength
    split
    · exact ⟨ha.2.2.1,ha.2.2.2.1⟩
    simp only [high]
    omega
  contradiction

lemma col_domain400 (hh : 400 ≤ h) (hi : 0 < (high h).reservedCols A i) :
    15*h ≤ 100*i ∧ 100*i ≤ 54*h := by
  obtain ⟨d,hd,he⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hi)
  have := roundUp_bounds (9*h) (by decide : 0 < 100)
  simp only [lengths,high,mem_Icc] at hd
  unfold receivers at he
  simp only [high] at he
  split_ifs at he <;> omega

end Reserve

namespace Sizing
variable (s : Sizing n m q h X) (hh : 400 ≤ h)
include s hh

lemma high_setup400 : (Reserve.high h).Good q :=
  Reserve.high_good400 hh (Reserve.q_lower s.params s.height)

omit hh in
lemma copies_scale400 : 25*h^4*copies n < 9*W n := by
  have h₄ : 25*h^4 ≤ 4*n^2 := by
    have e := Nat.pow_le_pow_left s.near 2
    rw [mul_pow,mul_pow,← pow_mul] at e
    exact e
  have he : 30 ≤ n := by have := s.start; omega
  exact (Nat.mul_le_mul_right _ h₄).trans_lt (copies_cost he)

lemma bill_capacity400 (A : Book n m q h long M U) :
    1000*h*(Reserve.high h).bill A < W n := by
  have hb := Nat.mul_le_mul_left h (Reserve.high_bill400 hh A)
  have he := Nat.mul_le_mul_right (h^3*copies n) hh
  nlinarith only [s.copies_scale400,hb,he,Nat.zero_le (h^3*copies n)]

end Sizing

namespace HighMargins

lemma paid400 (P : HighMargins A) (s : Sizing n m q h X) (hh : 400 ≤ h) :
    Paid (Reserve.high h) A := by
  have hb := s.bill_capacity400 hh A
  constructor
  · intro i
    by_cases he : 0 < (Reserve.high h).reservedRows A i
    · have hl : W n ≤ 1000*h*A.rawRows i := by
        rcases Reserve.row_domain400 hh he with ⟨ha,hb⟩|⟨ha,hb⟩
        · exact P.low i ha hb
        exact P.high i ha hb
      have hm := Nat.lt_of_mul_lt_mul_left (hb.trans_le hl)
      have hr := (Reserve.high h).row_bill A (i+1)
      rw [before_step] at hr
      omega
    omega
  intro i
  by_cases he : 0 < (Reserve.high h).reservedCols A i
  · obtain ⟨ha,hu⟩ := Reserve.col_domain400 hh he
    have hm := Nat.lt_of_mul_lt_mul_left (hb.trans_le (P.middle i ha hu))
    have hc := (Reserve.high h).col_bill A (i+1)
    rw [before_step] at hc
    omega
  omega

end HighMargins
end
end Furedi.Outer.Design
