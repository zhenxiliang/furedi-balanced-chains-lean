import ProbBase
import EXDefs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

def indicator (P : Prop) : ℝ := if P then 1 else 0

def allHit (Z : Ω → α → Prop) (s : Finset α) (ω : Ω) : Prop := ∀ i∈s,Z ω i
def noneHit (Z : Ω → α → Prop) (s : Finset α) (ω : Ω) : Prop := ∀ i∈s,¬Z ω i

/-- Homogeneous upper and lower cylinder bounds. No independence
between distinct indicators is assumed. -/
structure Cylinder (μ : Law Ω) (Z : Ω → α → Prop) (s : Finset α) (p : ℝ) : Prop where
  lo : 0 ≤ p
  hi : p ≤ 1
  up : ∀ T⊆s, μ.prob (allHit Z T) ≤ p^T.card
  down : ∀ T⊆s, μ.prob (noneHit Z T) ≤ (1-p)^T.card

def mass (Z : Ω → α → Prop) (T : Finset α) (ω : Ω) := ∑ i∈T,indicator (Z ω i)
def fraction (Z : Ω → α → Prop) (T : Finset α) (ω : Ω) := mass Z T ω / T.card

lemma Cylinder.complement (h : Cylinder μ Z s p) :
    Cylinder μ (fun w i => ¬Z w i) s (1-p) := by
  refine ⟨sub_nonneg.mpr h.hi,sub_le_self _ h.lo,h.down,?_⟩
  intro U sub
  have e : noneHit (fun w i => ¬Z w i) U = allHit Z U := by
    funext w; simp only [noneHit,allHit,not_not]
  rw [e,sub_sub_cancel]
  exact h.up U sub

omit [Fintype Ω] in
lemma opposite (Z : Ω → α → Prop) (T : Finset α) (ω : Ω) :
    mass (fun w i => ¬Z w i) T ω = T.card - mass Z T ω := by
  apply eq_sub_of_add_eq
  unfold mass
  rw [←sum_add_distrib]
  have e (i) : indicator (¬Z ω i) + indicator (Z ω i) = 1 := by
    by_cases h : Z ω i <;> simp [indicator,h]
  simp [e]

lemma localize (h : Cylinder μ Z s p) (sub : T⊆s) : Cylinder μ Z T p :=
  ⟨h.lo,h.hi,fun _ a => h.up _ (a.trans sub), fun _ a => h.down _ (a.trans sub)⟩

lemma scalar (μ : Law Ω) (P : Ω → Prop) (c : ℝ) :
    μ.avg (fun w => if P w then c else 0) = c*μ.prob P := by
  rw [Law.prob,←Law.avg_scale]
  simp [mul_ite]

lemma finite_sum (μ : Law Ω) (T : Finset α) (g : α → Ω → ℝ) :
    μ.avg (fun w => ∑ i∈T,g i w) = ∑ i∈T,μ.avg (g i) := by
  simp only [Law.avg,mul_sum]
  rw [sum_comm]

lemma Cylinder.product (h : Cylinder μ Z s p) (sub : T⊆s) (x y : ℝ)
    (xp : 0≤x) (yp : 0≤y) :
    μ.avg (fun w => ∏ i∈T,(x * indicator (Z w i) + y)) ≤ (x*p+y)^T.card := by
  classical
  rw [←prod_const]
  simp_rw [prod_add]
  rw [finite_sum μ T.powerset (fun U w =>
    (∏ i∈U,x * indicator (Z w i)) * ∏ _ ∈ T\U,y)]
  apply sum_le_sum
  intro U u
  have m := h.up U ((mem_powerset.mp u).trans sub)
  simp only [indicator,prod_mul_distrib,prod_const,prod_ite_zero,prod_const_one,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  have eq : (fun w => if ∀ i∈U, Z w i then x^U.card * y^(T\U).card else 0) =
      (fun w => if allHit Z U w then x^U.card * y^(T\U).card else 0) := by
    funext w
    by_cases z : allHit Z U w
    · rw [if_pos z];exact if_pos z
    rw [if_neg z];exact if_neg z
  rw [eq,scalar]
  exact (mul_le_mul_of_nonneg_left m (by positivity : 0≤ x^U.card*y^(T\U).card)).trans_eq (by ring)

end
end Furedi.Concentration
