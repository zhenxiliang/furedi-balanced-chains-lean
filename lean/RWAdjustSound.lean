import RWAdjust

/-! The same price test computes pointwise and cumulative bounds. -/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {n m q h nlo nhi : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]

namespace Domain
variable (D : Domain n h nlo nhi) (A : Book n m q h long M U)
include D

lemma collected (f : ℕ → Bool) :
    let Y := Reserve.middle h
    let C := collect h nlo nhi f
    C.adjLow.Holds n (∑ d ∈ Y.lengths, if f Y.I then Y.receivers n d else 0) ∧
    C.adjHigh.Holds n (∑ d ∈ Y.lengths,
      if f (Y.donorLength n A.additions d) then Y.donors n A.additions d else 0) ∧
    C.adjPos.Holds n (∑ d ∈ Y.lengths,
      ((if f (Y.I+d) then Y.receivers n d else 0) +
       (if f Y.J then Y.donors n A.additions d else 0))) := by
  let Y := Reserve.middle h
  refine ⟨D.receivers_holds f (fun _ => Y.I),
    D.donors_holds A f (fun d => Y.J+Y.C d) Y.K₀,?_⟩
  rw [sum_add_distrib]
  have hc := D.donors_holds A f (fun _ => Y.J) Y.J
  simp only [ite_self] at hc
  exact (D.receivers_holds f (fun d => Y.I+d)).add hc

lemma adjust (i : ℕ) :
    (Middle.adjust h nlo nhi i).adjLow.Holds n (lowAt A i) ∧
    (Middle.adjust h nlo nhi i).adjHigh.Holds n (highAt A i) ∧
    (Middle.adjust h nlo nhi i).adjPos.Holds n ((Reserve.middle h).reservedCols A i) := by
  simpa only [Middle.adjust,beq_iff_eq,lowAt,highAt,Reserve.reservedCols]
    using D.collected A (fun j => j == i)

lemma adjustSum (k : ℕ) :
    (Middle.adjustSum h nlo nhi k).adjLow.Holds n (before (lowAt A) k) ∧
    (Middle.adjustSum h nlo nhi k).adjHigh.Holds n (before (highAt A) k) ∧
    (Middle.adjustSum h nlo nhi k).adjPos.Holds n (before ((Reserve.middle h).reservedCols A) k) := by
  have h := D.collected A (fun j => decide (j < k))
  simp only [decide_eq_true_eq] at h
  refine ⟨?_,?_,?_⟩
  · unfold before lowAt
    rw [sum_comm]
    simp only [sum_ite_eq,mem_range]
    exact h.1
  · unfold before
    simp only [highAt]
    rw [sum_comm]
    simp only [sum_ite_eq,mem_range]
    exact h.2.1
  unfold before Reserve.reservedCols
  rw [sum_comm]
  simp only [sum_add_distrib,sum_ite_eq,mem_range] at h ⊢
  exact h.2.2

end Domain
end
end Furedi.Outer.Design.Middle
