import RWInstalled

/-! The positive phases have exactly the same mass on both sides.
From this and total volume one obtains common boundaries for every
phase, including the ordinary phase. -/
namespace Furedi.Outer.Design
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {n m q h d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

namespace Reserve

lemma units (Y : Reserve h) (n d : ℕ) (x : ℕ → ℕ) :
    Y.receivers n d + Y.reservedExtra n x d =
      if Y.periodic n x d then Y.C d * copies n else x d := by
  unfold receivers reservedExtra periodic
  split_ifs <;> omega

lemma volume (Y : Reserve h) (A : Book n m q h long M U) (d : ℕ) :
    (Y.receivers n d + Y.reservedExtra n A.additions d) * d =
      Y.donors n A.additions d * Y.pin A d := by
  rw [Y.units,donors,pin]
  split
  · ring
  rfl

end Reserve

namespace Flow.Data
variable {F : Flow Y A} (D : F.Data)

lemma jobs_mass (hd : 0 < d) :
    D.jobs.mass d = if d ∈ Y.lengths then
      (Y.receivers n d + Y.reservedExtra n A.additions d)*d else 0 := by
  have hn : 0 ≠ d := Nat.ne_of_lt hd
  rw [Queue.mass,sum_filter,Fintype.sum_sum_type]
  simp only [jobs,job_qty,D.need,one_mul]
  change (∑ i, if F.recv i = d then F.goal i - F.orig i else 0) +
    (∑ t, if Y.extraPhase A t = d then Y.extraLen A t else 0) = _
  rw [F.sum_rods (fun i l _ u _ => if u = d then l-i else 0),
    Y.sum_supplement A (fun l u => if u = d then l else 0)]
  simp only [if_neg hn,mul_zero,sum_const_zero,zero_add,add_zero,
    Nat.add_sub_cancel_left,mul_ite,sum_ite_eq']
  split <;> simp [add_mul]

lemma stock_mass (hd : 0 < d) :
    D.stock.mass d = if d ∈ Y.lengths then
      Y.donors n A.additions d * Y.pin A d else 0 := by
  have hn : 0 ≠ d := Nat.ne_of_lt hd
  rw [Queue.mass,sum_filter,Fintype.sum_prod_type]
  simp only [stock,strip_qty,D.size,one_mul,Fintype.sum_bool,stockPhase,if_true,
    Bool.false_eq_true,if_false,if_neg hn,zero_add,Flow.size]
  rw [F.sum_rods (fun _ _ p _ g => if g = d then p else 0)]
  simp only [if_neg hn,mul_zero,sum_const_zero,zero_add,add_zero,mul_ite,sum_ite_eq']

lemma paired_mass (d : ℕ) (hd : 0 < d) : D.jobs.mass d = D.stock.mass d := by
  rw [D.jobs_mass hd,D.stock_mass hd,Y.volume]

lemma offsets (d : ℕ) : D.jobs.offset d = D.stock.offset d :=
  Queue.offsets F.phase_jobs F.phase_stock D.balanced D.paired_mass d

lemma same_phase {j : F.Job} {s : F.Strip} (hc : D.blocks.span j s) :
    F.jobPhase j = F.stockPhase s :=
  Queue.same_phase D.offsets hc

lemma jobs_reserved (hd : d ∈ Y.lengths) (hp : Y.periodic n A.additions d) :
    D.jobs.mass d = copies n * Y.C d * d := by
  rw [D.jobs_mass (mem_Icc.mp hd).1,if_pos hd,Y.units,if_pos hp,Nat.mul_comm (Y.C d)]

lemma stock_reserved (hd : d ∈ Y.lengths) (hp : Y.periodic n A.additions d) :
    D.stock.mass d = copies n * d * Y.C d := by
  rw [← D.paired_mass _ (mem_Icc.mp hd).1,D.jobs_reserved hd hp]
  ring

end Flow.Data
end
end Furedi.Outer.Design
