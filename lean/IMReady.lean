import IMReview

/-! Translating the leaf guards to paid reservations, two turning points
and an enclosure of every supplemental length. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

lemma Band.Holds.half {P : Band} {x : ℕ} (e : P.Holds n x) :
    (⟨P.lo/2,P.hi/2+1⟩ : Band).Realizes n ((x:ℝ)/2) := by
  have l : 2*(P.lo/2)*W n ≤ x*S :=
    (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)).trans e.1
  have g : x*S ≤ 2*(P.hi/2+1)*W n :=
    e.2.trans (Nat.mul_le_mul_right _ (by omega))
  have l' : 2*((P.lo/2:ℕ):ℝ)*W n ≤ (x:ℝ)*S := by exact_mod_cast l
  have g' : (x:ℝ)*S ≤ 2*((P.hi/2+1:ℕ):ℝ)*W n := by exact_mod_cast g
  constructor <;> dsimp only <;> linarith only [l',g']

lemma donor_range (hh : 40 ≤ h) {d : ℕ} (hd : d ∈ (Reserve.middle h).lengths)
    (n : ℕ) (g : ℕ → ℕ) :
    h+1 < (Reserve.middle h).donorLength n g d ∧
      (Reserve.middle h).donorLength n g d ≤ 3*h := by
  simp only [Reserve.lengths,Reserve.middle,mem_Icc] at hd
  have y := middle_cycle (d:=d) hh (by omega) (by omega)
  dsimp only at y
  have v := (cycle_scale (p:=6*h) (k:=5) (d:=d) (by omega) (by omega) (by omega)).1
  unfold Reserve.donorLength
  split <;> simp only [Reserve.middle] <;> omega

section
variable {M U' : Type} [Fintype M] [Fintype U'] (B : Book n m q h long M U')

lemma low_at_zero (hi : h/2 < i) : lowAt B i = 0 := by
  apply sum_eq_zero
  intro d _
  exact if_neg (by simp only [Reserve.middle];omega)

lemma high_at_zero (hh : 40 ≤ h) (hi : i ≤ h+1 ∨ 3*h < i) : highAt B i = 0 := by
  apply sum_eq_zero
  intro d hd
  exact if_neg (by have := donor_range hh hd n B.additions;omega)

lemma reserve_col_zero (hi : h+1 < i) :
    (Reserve.middle h).reservedCols B i = 0 := by
  apply sum_eq_zero
  intro d hd
  simp only [Reserve.lengths,Reserve.middle,mem_Icc] at hd
  simp only [Reserve.middle,if_neg (by omega : h/10+d ≠ i),
    if_neg (by omega : 2*h/5 ≠ i),zero_add]

end

namespace Context
variable {A : Model h long} (E : Context n m q h X L U long A)
include E

lemma additions (i : ℕ) : (A.additions i).Holds n (E.base.book.additions i) := by
  have e := E.base.additions_error i
  have l : 2*(E.base.book.additions i:ℝ) ≤
      2*(Design.fixedAt n q h X long i:ℝ) + chosenAt n q h X long i + h := by exact_mod_cast e.1
  have u : 2*(Design.fixedAt n q h X long i:ℝ) + chosenAt n q h X long i ≤
      2*(E.base.book.additions i:ℝ) + h := by exact_mod_cast e.2
  apply ((E.fixedAt i).real.add (E.pairedAt i).half).approx E.room
  rw [abs_le]
  constructor <;> linarith only [l,u,Nat.cast_nonneg (α:=ℝ) h]

lemma extras (z : A.fits) (hd : (Reserve.middle h).d₁ < i) :
    E.base.book.additions i = 0 := by
  rw [Model.fits,every_iff] at z
  apply E.base.additions_support _ _ hd
  · intro t ht he
    have a := (Bool.and_eq_true _ _).mp (z t ht) |>.1
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at a
    exact a.resolve_right (fun e => he.ne' ((E.fixed ht).zero_hi e))
  intro t ht he
  have a := (Bool.and_eq_true _ _).mp (z t ht) |>.2
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  exact a.resolve_right (fun e => he.ne' ((E.taken ht).zero_hi e))

lemma paid (dom : Domain n h a b) (ok : A.pays (adjust h a b)) :
    Paid (Reserve.middle h) E.base.book := by
  rw [Model.pays,every_iff] at ok
  have z := E.tall
  constructor
  · intro i
    rw [← low_add_high]
    by_cases hi : i ≤ 3*h
    · obtain ⟨l,u,_⟩ := dom.adjust E.base.book i
      exact (l.add u).compare ((E.rods hi).sub (E.target i))
        (of_decide_eq_true ((Bool.and_eq_true _ _).mp (ok i (Nat.lt_succ_of_le hi))).1)
    rw [low_at_zero _ (by omega),high_at_zero _ z (by omega),add_zero]
    exact Nat.zero_le _
  intro i
  by_cases hi : i ≤ 3*h
  · obtain ⟨_,_,p⟩ := dom.adjust E.base.book i
    exact p.compare ((E.target i).sub (E.rods hi))
      (of_decide_eq_true ((Bool.and_eq_true _ _).mp (ok i (Nat.lt_succ_of_le hi))).2)
  rw [reserve_col_zero _ (by omega)]
  exact Nat.zero_le _

lemma prepared (dom : Domain n h a b) (ok : A.reviewWith (adjust h a b)) :
    ∃ x y, 1 ≤ x ∧ x < h/2 ∧ h/2 ≤ y ∧ y ≤ h+1 ∧ Sorted (Reserve.middle h) E.base.book x y := by
  rw [Model.reviewWith,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨x,y,u,v,g,e,c⟩ := (E.signs ok.1.1).turns
  exact ⟨x,y,u,v,g,e,E.base.q_mid,Reserve.middle_good E.tall (by have := E.wide;omega),
    E.paid dom ok.1.2,c⟩

end Context

end Furedi.Outer.Design.Middle
