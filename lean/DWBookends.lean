import DWChart
import RWFourGrid

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Chart
open Round
variable {f g : ℕ → ℕ} {a b l u d e P k : ℕ}

def unitError : ℤ := 10^13

lemma value_error : signed unitError = 1/100000 := by norm_num [unitError,signed]

/-- Compact bounds on Ψ at the two changes of direction and at
grid boundaries. All numerators have the same integer denominator. -/
structure Frame where
  l₀ : ℕ
  l₁ : ℕ
  r₀ : ℕ
  r₁ : ℕ
  al : ℤ
  au : ℤ
  bl : ℤ
  bu : ℤ
  low : ℕ → ℤ
  high : ℕ → ℤ

namespace Frame
variable (J : Frame)
def interior (i : ℕ) : Bool := decide (0 < i ∧ i≤30000)
def between (i : ℕ) : Bool := decide (J.l₁ ≤ i ∧ i≤J.r₀) && interior i

def rawL : Curve where
  below i := -J.high i - unitError
  above i := -J.low i
  zeroAt i := decide (i=0)
  fullAt i := decide (J.l₁ ≤ i ∧ 0 < i ∧ i≤30000)
  valid i := decide (i≤J.l₀) && interior i

def rawH : Curve where
  below i := J.bl - J.high i - unitError
  above i := J.bu - J.low i
  zeroAt i := decide (i≤J.r₀ ∧ i≤30000)
  fullAt i := decide (30000 < i)
  valid i := decide (J.r₁ ≤ i) && interior i

def goalL : Curve where
  below i := min (J.low i) 0 - J.au - unitError
  above i := min (J.high i) 0 - J.al
  zeroAt i := decide (i≤J.l₀ ∧ i≤30000)
  fullAt i := J.between i && decide (unitError ≤ J.low i)
  valid := J.between

def goalH : Curve where
  below i := max (J.low i) 0 - unitError
  above i := max (J.high i) 0 + unitError
  zeroAt i := J.between i && decide (J.high i ≤ -unitError)
  fullAt i := decide (J.r₁ ≤ i ∧ 0 < i ∧ i≤30000)
  valid := J.between

end Frame

structure Accurate (J : Frame) (n q h X : ℕ) (long : Bool) (a b : ℕ) : Prop where
  left : J.l₀*h ≤ 10000*a ∧ 10000*a ≤ J.l₁*h
  right : J.r₀*h ≤ 10000*b ∧ 10000*b ≤ J.r₁*h
  a_bounds : signed J.al ≤ psiRatio n q h X long a ∧ psiRatio n q h X long a ≤ signed J.au
  b_bounds : signed J.bl ≤ psiRatio n q h X long b ∧ psiRatio n q h X long b ≤ signed J.bu
  point : ∀ i, 0 < i → i≤30000 →
    signed (J.low i) ≤ psiRatio n q h X long (i*h/10000) ∧
      psiRatio n q h X long (i*h/10000) ≤ signed (J.high i)

namespace Accurate
variable {J : Frame} (L : Accurate J n q h X long a b)
include L

lemma at_point (v : Frame.interior i) :
    signed (J.low i) ≤ psiRatio n q h X long (cut h q i-1) ∧
      psiRatio n q h X long (cut h q i-1) ≤ signed (J.high i) := by
  obtain ⟨a,b⟩ := of_decide_eq_true v
  rw [cut_fixed _ _ a b,Nat.add_sub_cancel]
  exact L.point _ a b

lemma small (v : i ≤ J.l₀) (z : i≤30000) : cut h q i ≤ a+1 := by
  by_cases p : i=0
  · simp [p,cut]
  rw [cut_fixed _ _ (Nat.pos_of_ne_zero p) z]
  have := (Nat.mul_le_mul_right h v).trans L.left.1
  omega

lemma late (v : i ≤ J.r₀) (z : i≤30000) : cut h q i ≤ b+1 := by
  by_cases p : i=0
  · simp [p,cut]
  rw [cut_fixed _ _ (Nat.pos_of_ne_zero p) z]
  have := (Nat.mul_le_mul_right h v).trans L.right.1
  omega

lemma after_left (v : J.l₁ ≤ i) (z : Frame.interior i) : a < cut h q i := by
  obtain ⟨a,b⟩ := of_decide_eq_true z
  rw [cut_fixed _ _ a b]
  have := L.left.2.trans (Nat.mul_le_mul_right h v)
  omega

lemma after_right (v : J.r₁ ≤ i) (z : Frame.interior i) : b < cut h q i := by
  obtain ⟨a,b⟩ := of_decide_eq_true z
  rw [cut_fixed _ _ a b]
  have := L.right.2.trans (Nat.mul_le_mul_right h v)
  omega

lemma center (v : J.between i) :
    signed (J.low i) ≤ psiRatio n q h X long (min b (max a (cut h q i-1))) ∧
      psiRatio n q h X long (min b (max a (cut h q i-1))) ≤ signed (J.high i) := by
  obtain ⟨e,p⟩ := Bool.and_eq_true _ _ |>.mp v
  obtain ⟨c,d⟩ := of_decide_eq_true e
  have l := L.after_left c p
  have r := L.late d (of_decide_eq_true p).2
  rw [max_eq_right (by omega),min_eq_right (by omega)]
  exact L.at_point p

end Accurate
end Chart

end
end Furedi.Outer.Design
