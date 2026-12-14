import RWAllowance
import DWStart

/-!
# Paying for the high reserve

The low row I, the possible long donors, and the two kinds of main
columns lie inside three fixed ratio intervals. On each interval the
same lower margin W/(1000h) suffices. The exact rounded costs are
strictly smaller than that margin.
-/
namespace Furedi.Outer.Design
open Finset Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n m q h X d i : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U}

structure HighMargins (A : Book n m q h long M U) : Prop where
  low : ∀ i, 6*h ≤ 100*i → 100*i ≤ 8*h → W n ≤ 1000*h*A.rawRows i
  middle : ∀ i, 15*h ≤ 100*i → 100*i ≤ 54*h → W n ≤ 1000*h*A.rawCols i
  high : ∀ i, 150*h ≤ 100*i → 100*i ≤ 210*h → W n ≤ 1000*h*A.rawRows i

namespace Reserve

lemma receiver_domain (hh : 10000 ≤ h) :
    6*h ≤ 100*(high h).I ∧ 100*(high h).I ≤ 8*h := by
  simp only [high]
  omega

lemma donor_domain (hh : 10000 ≤ h) (hd : d ∈ (high h).lengths)
    (n : ℕ) (x : ℕ → ℕ) :
    150*h ≤ 100*(high h).donorLength n x d ∧ 100*(high h).donorLength n x d ≤ 210*h := by
  simp only [lengths,high,mem_Icc] at hd
  have he := large_cycle (d := d) hh (by omega) (by omega)
  dsimp only at he
  unfold donorLength
  split <;> simp only [high] <;> omega

lemma target_domain (hh : 10000 ≤ h) (hd : d ∈ (high h).lengths)
    (hl : (high h).d₀ ≤ d) :
    15*h ≤ 100*((high h).I+d) ∧ 100*((high h).I+d) ≤ 54*h := by
  have := roundUp_bounds (9*h) (by decide : 0 < 100)
  simp only [lengths,high,mem_Icc] at hd hl ⊢
  omega

lemma row_domain (hh : 10000 ≤ h) (hi : 0 < (high h).reservedRows A i) :
    (6*h ≤ 100*i ∧ 100*i ≤ 8*h) ∨ (150*h ≤ 100*i ∧ 100*i ≤ 210*h) := by
  obtain ⟨d,hd,he⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hi)
  by_cases hl : (high h).I = i
  · subst i
    exact Or.inl (receiver_domain hh)
  rw [if_neg hl,zero_add] at he
  split at he
  next hx =>
    subst i
    exact Or.inr (donor_domain hh hd n A.additions)
  contradiction

lemma col_domain (hh : 10000 ≤ h) (hi : 0 < (high h).reservedCols A i) :
    15*h ≤ 100*i ∧ 100*i ≤ 54*h := by
  obtain ⟨d,hd,he⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hi)
  by_cases hl : (high h).J = i
  · subst i
    simp only [high]
    omega
  rw [if_neg hl,add_zero] at he
  split at he
  next hx =>
    subst i
    unfold receivers at he
    split at he
    next hd' => exact target_domain hh hd hd'
    contradiction
  contradiction

end Reserve

namespace HighMargins
variable (P : HighMargins A) (s : Sizing n m q h X) (hh : 10000 ≤ h)
include s hh

lemma sufficient {u v : ℕ} (hu : u ≤ 4*h^2*copies n)
    (hv : W n ≤ 1000*h*v) : u ≤ v := by
  have hh' : u ≤ 10*h^2*copies n := hu.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 4 ≤ 10)))
  have hl := (Nat.mul_le_mul_left (1000*h) hh').trans_lt (copies_capacity hh s.near)
  exact (Nat.lt_of_mul_lt_mul_left (hl.trans_le hv)).le

include P

lemma paid : Paid (Reserve.high h) A := by
  have G := Reserve.high_sized hh
  constructor
  · intro i
    by_cases hi : 0 < (Reserve.high h).reservedRows A i
    · apply sufficient s hh (G.row A i)
      rcases Reserve.row_domain hh hi with ⟨hx,hy⟩|⟨hx,hy⟩
      · exact P.low i hx hy
      exact P.high i hx hy
    omega
  intro i
  by_cases hi : 0 < (Reserve.high h).reservedCols A i
  · obtain ⟨hx,hy⟩ := Reserve.col_domain hh hi
    exact sufficient s hh (G.col A i) (P.middle i hx hy)
  omega

end HighMargins
end
end Furedi.Outer.Design
