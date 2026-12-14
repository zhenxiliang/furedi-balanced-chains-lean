import RWInventory
import RWPhases

/-! Exact lengths, depths and phases after installing the labels. -/
namespace Furedi.Outer.Design.Flow
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {n m q h d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}

namespace Data
variable (D : F.Data)

@[simp] lemma kept (i : F.Rod) : D.plan.kept i = F.depth i := by
  change min (q+1-F.birth i) ((A.main (F.main i).1).len long) = _
  rw [F.original,F.main_len]
  rfl

@[simp] lemma need (j : F.Job) : D.plan.need j = F.demand j := by
  rcases j with i|t
  · change (A.main (F.main i).1).len long - (q+1-F.birth i) = _
    rw [F.main_len,F.original]
    rfl
  exact D.extra_len t

@[simp] lemma start (s : F.Strip) : (D.plan.strip s).depth = F.start s := by
  rcases s with ⟨i,_|_⟩ <;>
    simp only [Plan.strip,Flow.start,kept,if_true,Bool.false_eq_true,if_false,add_zero]
  rfl

@[simp] lemma size (s : F.Strip) : (D.plan.strip s).len = F.size s := by
  rcases s with ⟨i,_|_⟩
  · rfl
  simp only [Plan.strip,Plan.reserve,Flow.size,Flow.start,kept,if_true]
  rw [F.original]
  exact Nat.sub_sub _ _ _

def jobs : Queue (fun j => F.counts.jobQty j * D.plan.need j) ℕ :=
  ⟨F.jobPhase,F.demand⟩

def stock : Queue (fun s => F.counts.stripQty s * (D.plan.strip s).len) Position :=
  ⟨F.stockPhase,F.key⟩

def blocks : Blocks D.plan F.counts := ⟨D.jobs.line,D.stock.line⟩

lemma balanced :
    (∑ j, F.counts.jobQty j * D.plan.need j) =
    ∑ s, F.counts.stripQty s * (D.plan.strip s).len :=
  (F.counts.jobs D.plan).total.symm.trans
    (((F.counts.expand D.plan).balance D.params D.totals.rods D.totals.census).trans
      (F.counts.supplies D.plan).total)

end Data

variable (F : Flow Y A)

lemma phase_jobs (j : F.Job) : F.jobPhase j ≤ Y.d₁ := by
  rcases j with (i|(s|s))|(t|t)
  · exact Nat.zero_le _
  · exact (mem_Icc.mp s.1.property).2
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  exact (mem_Icc.mp t.1.property).2

lemma phase_stock (s : F.Strip) : F.stockPhase s ≤ Y.d₁ := by
  rcases s with ⟨i,z⟩
  cases z
  · rcases i with i|(t|t)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    exact (mem_Icc.mp t.1.property).2
  exact Nat.zero_le _

lemma reserved_job {j : F.Job} (hj : 0 < F.jobPhase j) :
    F.demand j = F.jobPhase j := by
  rcases j with (i|(s|s))|(t|t)
  · exact (Nat.lt_irrefl 0 hj).elim
  · change Y.I + s.1.val - Y.I = s.1.val
    omega
  · exact (Nat.lt_irrefl 0 hj).elim
  · exact (Nat.lt_irrefl 0 hj).elim
  rfl

lemma reserved_stock {s : F.Strip} (hs : 0 < F.stockPhase s) (G : Y.Good q) :
    F.size s = Y.pin A (F.stockPhase s) ∧ F.start s = Y.J := by
  rcases s with ⟨i,z⟩
  cases z
  · rcases i with i|(t|t)
    · exact (Nat.lt_irrefl 0 hs).elim
    · exact (Nat.lt_irrefl 0 hs).elim
    refine ⟨rfl,?_⟩
    have hb := Reserve.pin_fits G A t.1.val
    change min (Y.donorLength n A.additions t.1.val) Y.J + 0 = Y.J
    omega
  exact (Nat.lt_irrefl 0 hs).elim

lemma reserved_head {j : F.Job} (h : 0 < F.jobPhase j) (he : Y.d₀ ≤ F.jobPhase j)
    (D : F.Data) : 0 < (D.plan.head j).len := by
  rcases j with i|(t|t)
  · exact D.plan.kept_pos i
  · exact (Nat.lt_irrefl 0 h).elim
  have hz : Y.reservedExtra n A.additions t.1.val = 0 := if_pos he
  exact (Nat.ne_of_gt (Nat.zero_lt_of_lt t.2.isLt) hz).elim

end
end Furedi.Outer.Design.Flow
