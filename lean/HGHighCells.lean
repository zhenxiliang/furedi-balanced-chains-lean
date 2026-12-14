import DWRank
import HGStep

/-! Fixed rational windows for the two sign changes. All endpoints are
in units of 1/10000 of the height. Only sixteen windows are needed away
from the two short zones where the first differences are used. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Round
namespace SignCells

def allCells (test : ℕ → ℕ → Bool) (b : ℕ) : ℕ → List ℕ → Bool
  | a,[] => test a b
  | a,c :: cs => test a c && allCells test b c cs

lemma locate {test : ℕ → ℕ → Bool} {a b : ℕ} (cs : List ℕ)
    (ok : allCells test b a cs) (l : a*h ≤ 10000*i) (u : 10000*i ≤ b*h) :
    ∃ x y, x*h ≤ 10000*i ∧ 10000*i ≤ y*h ∧ test x y := by
  induction cs generalizing a with
  | nil => exact ⟨a,b,l,u,ok⟩
  | cons c cs ih =>
    rw [allCells,Bool.and_eq_true] at ok
    rcases le_total (10000*i) (c*h) with e|e
    · exact ⟨a,c,l,e,ok.1⟩
    exact ih ok.2 e

def positive (v a b : ℕ) :=
  decide (ghi (10000+a) (10000+b) + v ≤ glo (10000-b) (10002-a))

def negative (v a b : ℕ) :=
  decide (ghi (10000-b) (10002-a) + v ≤ glo (10000+a) (10000+b))

theorem above (l : 1203*h ≤ 10000*i) (u : 10000*i ≤ 8811*h) :
    ∃ x y, x*h ≤ 10000*i ∧ 10000*i ≤ y*h ∧ positive (10^14) x y :=
  locate [1861,2837,4177,5753,7177,8098,8541,8718,8783,8806] (by decide +kernel) l u

theorem below (l : 8834*h ≤ 10000*i) (u : 10000*i ≤ 10001*h) :
    ∃ x y, x*h ≤ 10000*i ∧ 10000*i ≤ y*h ∧ negative (10^14) x y :=
  locate [8846,8881,8984,9308] (by decide +kernel) l u

theorem paid (l : 1500*h ≤ 10000*i) (u : 10000*i ≤ 5400*h) :
    ∃ x y, x*h ≤ 10000*i ∧ 10000*i ≤ y*h ∧ positive (7*10^16) x y :=
  locate [1776,2184,2770,3570,4570] (by decide +kernel) l u

lemma real_le_of_sum {a b c : ℕ} (e : a+b ≤ c) : real a + real b ≤ real c := by
  rw [real,real,real,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast e) sp.le

lemma left_rank : real (rhi 10000) + real (rhi 8810) ≤ 1 := by
  have e : rhi 10000 + rhi 8810 ≤ Round.scale := by decide +kernel
  exact (real_le_of_sum e).trans_eq (div_self sp.ne')

lemma right_rank : 1 ≤ real (rlo 10001) + real (rlo 8799) := by
  have e : Round.scale ≤ rlo 10001 + rlo 8799 := by decide +kernel
  rw [real,real,← add_div,← Nat.cast_add]
  exact (one_le_div sp).mpr (by exact_mod_cast e)

lemma signed_le_of_le {x y : ℤ} (e : x ≤ y) : signed x ≤ signed y := by
  unfold signed
  exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)

lemma left_type : signed (dhi 8796 8812) ≤ 0 :=
  (signed_le_of_le (y:=0) (by decide +kernel)).trans_eq (by norm_num [signed])

lemma left_rod : signed (dhi 11189 11203) ≤ -(1/2) :=
  (signed_le_of_le (y:=-500000000000000000) (by decide +kernel)).trans_eq (by norm_num [signed])

lemma right_type : 3/2 ≤ signed (dlo 1165 1190) := by
  apply le_trans _ (signed_le_of_le (x:=1500000000000000000) (by decide +kernel))
  norm_num [signed]

lemma right_rod : -(1/2) ≤ signed (dlo 18811 18834) := by
  apply le_trans _ (signed_le_of_le (x:=-500000000000000000) (by decide +kernel))
  norm_num [signed]

lemma small_rod : 1/2 ≤ real (glo 10000 11189) := by
  have e : 500000000000000000 ≤ glo 10000 11189 := by decide +kernel
  apply le_trans (b:=real 500000000000000000)
  · norm_num [real,Round.scale]
  exact div_le_div_of_nonneg_right (by exact_mod_cast e) sp.le

lemma normal : real (10^14) = 1/10000 := by norm_num [real,Round.scale]

end SignCells

end Furedi.Outer.Design
