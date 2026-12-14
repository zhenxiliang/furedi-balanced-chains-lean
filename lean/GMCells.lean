import GMEval
import HGHighCells

/-! Fixed integer comparisons for every height at least 400.
Each interval bound is checked by reduction, including both mode choices. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Real ExactFlow
variable {a b : ℕ}
set_option exponentiation.threshold 4096
namespace Medium
open Round (real signed sp)

def positive (v a b : ℕ) :=
  decide (ghi (10000+a) (10000+b) + v ≤ glo (10000-b) (10050-a))

def negative (v a b : ℕ) :=
  decide (ghi (10000-b) (10050-a) + v ≤ glo (10000+a) (10000+b))

theorem above (l : 1300*h ≤ 10000*i) (u : 10000*i ≤ 8765*h) :
    ∃ x y, x*h ≤ 10000*i ∧ 10000*i ≤ y*h ∧ positive (10^14) x y :=
  SignCells.locate [1883,2749,3954,5423,6847,7862,8398,8629,8719,8752,8764] (by decide +kernel) l u

theorem below (l : 8930*h ≤ 10000*i) (u : 10000*i ≤ 10025*h) :
    ∃ x y, x*h ≤ 10000*i ∧ 10000*i ≤ y*h ∧ negative (10^14) x y :=
  SignCells.locate [8942,8978,9089,9455] (by decide +kernel) l u

theorem paid (l : 1500*h ≤ 10000*i) (u : 10000*i ≤ 5400*h) :
    ∃ x y, x*h ≤ 10000*i ∧ 10000*i ≤ y*h ∧ positive (5*10^16) x y :=
  SignCells.locate [1777,2189,2784,3601,4628] (by decide +kernel) l u

lemma left_rank : real (rhi 10000) + real (rhi 8850) ≤ 1 := by
  have e : rhi 10000 + rhi 8850 ≤ Round.scale := by decide +kernel
  exact (SignCells.real_le_of_sum e).trans_eq (div_self sp.ne')

lemma right_rank : 1 ≤ real (rlo 10025) + real (rlo 8750) := by
  have e : Round.scale ≤ rlo 10025 + rlo 8750 := by decide +kernel
  rw [real,real,← add_div,← Nat.cast_add]
  exact (one_le_div sp).mpr (by exact_mod_cast e)

lemma left_type : signed (dhi 8675 8900) ≤ 0 :=
  (SignCells.signed_le_of_le (y:=0) (by decide +kernel)).trans_eq (by norm_num [signed])

lemma left_rod : signed (dhi 11125 11300) ≤ -(1/2) :=
  (SignCells.signed_le_of_le (y:=-500000000000000000) (by decide +kernel)).trans_eq
    (by norm_num [signed])

lemma right_type : 3/2 ≤ signed (dlo 1045 1260) := by
  apply le_trans _ (SignCells.signed_le_of_le (x:=1500000000000000000) (by decide +kernel))
  norm_num [signed]

lemma right_rod : -(1/2) ≤ signed (dlo 18765 18930) := by
  apply le_trans _ (SignCells.signed_le_of_le (x:=-500000000000000000) (by decide +kernel))
  norm_num [signed]

lemma small_rod : 1/2 ≤ real (glo 10000 11125) := by
  have e : 500000000000000000 ≤ glo 10000 11125 := by decide +kernel
  apply le_trans (b:=real 500000000000000000)
  · norm_num [real,Round.scale]
  exact div_le_div_of_nonneg_right (by exact_mod_cast e) sp.le

lemma first_rod : real (ghi 10000 10025) ≤ 1 := by
  have e : ghi 10000 10025 ≤ Round.scale := by decide +kernel
  exact (div_le_one sp).mpr (by exact_mod_cast e)

private def midCell (a b : ℕ) :=
  decide (7*10^17 ≤ glo a b ∧ ghi a b ≤ 8*10^17)

lemma central_gap (l : 8750*h ≤ 10000*i) (u : 10000*i ≤ 10000*h) :
    ∃ a b, a*h ≤ 10000*i ∧ 10000*i ≤ b*h ∧
      7/10 ≤ real (glo a b) ∧ real (ghi a b) ≤ 8/10 := by
  obtain ⟨a,b,ha,hb,e⟩ := SignCells.locate (test:=midCell)
    [9187,9551,9806,9975] (by decide +kernel) l u
  obtain ⟨x,y⟩ := of_decide_eq_true e
  refine ⟨a,b,ha,hb,?_,?_⟩
  · apply le_trans (b:=real (7*10^17)) (by norm_num [real,Round.scale])
    exact div_le_div_of_nonneg_right (by exact_mod_cast x) sp.le
  · apply le_trans (b:=real (8*10^17)) _ (by norm_num [real,Round.scale])
    exact div_le_div_of_nonneg_right (by exact_mod_cast y) sp.le

end Medium

end Furedi.Outer.Design
