import RWMiddleDefs
import RWLoss

/-! Scaled integer corrections for all volume tests at one leaf. -/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 1000000

variable {n m q h nlo nhi d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U}

def loss (h nlo nhi : ℕ) :=
  (pad nlo nhi (rc h)).hi + (Reserve.middle h).K₀ * (pad nlo nhi (spec h)).hi

def extra (P : Processed) (d : ℕ) :=
  Band.total (fun i => (P.additions (i+1)).times (i+1)) d

namespace Domain
variable (D : Domain n h nlo nhi) (A : Book n m q h long M U)

lemma special_cost :
    (Reserve.middle h).specialTotal A ≤ (Reserve.middle h).K₀ * rareCount A := by
  rw [rareCount,mul_sum]
  apply sum_le_sum
  intro d _
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

include D

lemma pick_cost : (Reserve.middle h).pickVolume A ≤ rc h * copies n := by
  let Y := Reserve.middle h
  have h₀ : Y.pick A 0 = 0 := by simp [Reserve.pick,Reserve.lengths,Y]
  have hs : (∑ d ∈ Icc 1 (Y.d₀-1), Y.pick A d*d) = Y.pickVolume A := by
    refine sum_subset (fun d hd => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (D.rare_le hd)).2)) ?_
    intro d _ hn
    by_cases hd : d = 0
    · rw [hd,mul_zero]
    have he : Y.d₀ ≤ d := by rw [mem_Icc] at hn; omega
    simp [Reserve.pick,Reserve.reservedExtra,he]
  change Y.pickVolume A ≤ _
  rw [← hs,rc,positiveSum_eq,sum_mul]
  apply sum_le_sum
  intro d _
  have he : Y.pick A d ≤ Y.C d * copies n := by
    unfold Reserve.pick Reserve.reservedExtra
    split_ifs <;> omega
  exact (Nat.mul_le_mul_right d he).trans_eq (by dsimp only [Y]; ring)

lemma loss_cost :
    ((Reserve.middle h).pickVolume A + (Reserve.middle h).specialTotal A) * S ≤
      loss h nlo nhi * W n := by
  rw [loss,add_mul,add_mul]
  apply Nat.add_le_add
  · exact (Nat.mul_le_mul_right S (D.pick_cost A)).trans D.pad_rc.2
  apply (Nat.mul_le_mul_right S (special_cost A)).trans
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right S (D.rare_le_spec A)).trans D.pad_spec.2)

end Domain

namespace Processed.Sound
variable {P : Processed} {F : Flow (Reserve.middle h) A} {Z : Axes F}
    (C : P.Sound Z)
include C

lemma extra_holds (hd : d ≤ (Reserve.middle h).d₁) :
    (extra P d).Holds n ((Reserve.middle h).fullPrefix A (d+1)) := by
  let Y := Reserve.middle h
  have he : Y.fullPrefix A (d+1) = ∑ i ∈ range d, (i+1)*A.additions (i+1) := by
    have h₁ := before_filter (fun i => A.additions i*i) (Y.d₁+1) (d+1) (by exact Nat.succ_le_succ hd)
    rw [Reserve.fullPrefix,h₁,before,sum_range_succ',mul_zero,add_zero]
    exact sum_congr rfl (fun i _ => Nat.mul_comm _ _)
  rw [he]
  refine Band.total_holds ?_
  intro i hi
  exact (C.additions _ (mem_Icc.mpr ⟨Nat.succ_pos _,Nat.le_trans hi hd⟩)).times _

lemma before_extra (D : Domain n h nlo nhi) (hd : d ∈ (Reserve.middle h).lengths) :
    (extra P (d-1)).lo * W n + (Reserve.middle h).specialTotal A * S ≤
      (Reserve.middle h).supplements A d * S + loss h nlo nhi * W n := by
  have hc := C.extra_holds (d := d-1) ((Nat.sub_le _ _).trans (mem_Icc.mp hd).2)
  rw [Nat.sub_add_cancel (mem_Icc.mp hd).1] at hc
  have hu := Nat.mul_le_mul_right S ((Reserve.middle h).fullPrefix_le A d)
  rw [add_mul] at hu
  have hl := D.loss_cost A
  rw [add_mul] at hl
  have := hc.1
  omega

lemma through_extra (hd : d ∈ (Reserve.middle h).lengths) :
    (Reserve.middle h).supplements A (d+1) * S ≤ (extra P d).hi * W n :=
  (Nat.mul_le_mul_right S ((Reserve.middle h).supplements_le A _)).trans
    (C.extra_holds (mem_Icc.mp hd).2).2

end Processed.Sound
end Furedi.Outer.Design.Middle
