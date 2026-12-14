import RWMargins

/-! Ordinary demand volume is exactly the matrix deficit below the
cutoff plus the still unreserved supplement volume below that cutoff. -/
namespace Furedi.Outer.Design.Flow.Data
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {n m q h : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}
    (D : F.Data)

lemma jobs_prior (x : ℕ) : D.jobs.prior x = F.demandVol x := by
  rw [Queue.prior,sum_filter,Fintype.sum_sum_type]
  simp only [jobs,job_qty,D.need,one_mul]
  change (∑ i, if F.recv i = 0 ∧ F.goal i - F.orig i < x then F.goal i - F.orig i else 0) +
    (∑ t, if Y.extraPhase A t = 0 ∧ Y.extraLen A t < x then Y.extraLen A t else 0) = _
  rw [F.sum_rods (fun i l _ u _ => if u = 0 ∧ l-i < x then l-i else 0),
    Y.sum_supplement A (fun l u => if u = 0 ∧ l < x then l else 0)]
  have hx (d : ℕ) (hd : d ∈ Y.lengths) : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hd).1
  have hz (d : ℕ) : Y.J - Y.donorLength n A.additions d = 0 := by
    have := Reserve.pin_fits D.good A d
    omega
  simp only [true_and,hz,ite_self,mul_zero,sum_const_zero,add_zero,
    Nat.add_sub_cancel_left]
  have zero (f : ℕ → ℕ) : (∑ d ∈ Y.lengths, f d * (if d = 0 ∧ d < x then d else 0)) = 0 := by
    apply sum_eq_zero
    intro d hd
    rw [if_neg (fun h => hx d hd h.1),mul_zero]
  rw [zero,zero,add_zero,add_zero]
  simp only [demandVol,low,Reserve.supplements,mul_ite,mul_zero]

lemma jobs_upto (x : ℕ) : D.jobs.upto x = F.demandVol (x+1) := by
  rw [← D.jobs_prior]
  simp only [Queue.upto,Queue.prior,Nat.lt_succ_iff]

end
end Furedi.Outer.Design.Flow.Data
