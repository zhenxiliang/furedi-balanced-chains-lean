import HGHighGap

/-! Only the two narrow unresolved ranges need first differences.
All sign and location conclusions are independent of rounding choices
outside the prescribed apportionment. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

structure Tight (h a b : ℕ) : Prop where
  left_lo : 1188*h ≤ 10000*a
  left_hi : 10000*a ≤ 1204*h
  right_lo : 8810*h ≤ 10000*b
  right_hi : 10000*b ≤ 8835*h

structure EdgeSteps (D : Base n m q h X long) : Prop where
  rise : ∀ i, 1189*h ≤ 10000*i → 10000*i ≤ 1203*h →
    D.book.targets i + rods n q (i+1) < D.book.targets (i+1) + rods n q i
  fall : ∀ i, 8811*h ≤ 10000*i → 10000*i ≤ 8834*h →
    D.book.targets (i+1) + rods n q i < D.book.targets i + rods n q (i+1)

namespace Base
variable (D : Base n m q h X long) (hh : 10000 ≤ h)
include D hh

lemma high_sign_of_steps (g : EdgeSteps D) : SignTest D.book := by
  refine ⟨D.high_positive hh (by omega) (by omega),?_,?_⟩
  · intro i hi hu e
    by_cases k : 10000*i ≤ 1189*h
    · rw [D.high_nonactive hh hi k] at e
      omega
    by_cases a : 1203*h ≤ 10000*(i+1)
    · exact D.high_positive hh a (by omega)
    have := g.rise i (by omega) (by omega)
    omega
  intro i hi hu e
  by_cases k : 10000*i ≤ 8811*h
  · have := D.high_positive hh (by omega) k
    omega
  by_cases a : 8834*h ≤ 10000*(i+1)
  · exact (D.high_negative hh a (by omega)).le
  have := g.fall i (by omega) (by omega)
  omega

lemma high_location {a b : ℕ} (p : 1 ≤ a) (la : a < h/2)
    (lb : h/2 ≤ b) (ub : b ≤ h+1) (C : Turns D.book a b) : Tight h a b := by
  constructor
  · by_contra! e
    have t := C.middle (a+1) (by omega) (by omega)
    rw [D.high_nonactive hh (by omega) (by omega)] at t
    have w := D.small_margin hh (i:=a+1) (by omega) (by omega)
    rw [Nat.eq_zero_of_le_zero t,mul_zero] at w
    have := ExactFlow.width_pos n
    omega
  · by_contra! e
    have z := D.high_positive hh (i:=a) (by omega) (by omega)
    exact not_le_of_gt z (C.low _ le_rfl)
  · by_contra! e
    have z := D.high_positive hh (i:=b+1) (by omega) (by omega)
    exact not_le_of_gt z (C.high _ (by omega))
  · by_contra! e
    have z := D.high_negative hh (by omega) ub
    exact not_le_of_gt z (C.middle _ (by omega) le_rfl)

theorem sorted_of_steps (g : EdgeSteps D) :
    ∃ a b, Tight h a b ∧ Sorted (Reserve.high h) D.book a b := by
  obtain ⟨a,b,pa,la,lb,ub,C⟩ := (D.high_sign_of_steps hh g).turns
  have hq := D.high_space hh
  exact ⟨a,b,D.high_location hh pa la lb ub C,
    D.q_mid,Reserve.high_good hh (by omega),D.high_paid hh,C⟩

lemma high_extras (hr : (Reserve.high h).d₁ < i) : D.book.additions i = 0 := by
  simp only [Reserve.high] at hr
  exact D.high_supplement_cap hh (by omega)

end Base

end Furedi.Outer.Design
