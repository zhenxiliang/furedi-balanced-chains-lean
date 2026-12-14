import NCCurve
import EXTests

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

open ExactFlow
lemma quadratic (hd : 0<δ) (hp : 0<p) :
    let t := δ/(p+δ/3)
    0≤t ∧ t<3 ∧ p*t+p*t^2/(2*(1-t/3))-t*(p+δ) =
      -(δ^2/(2*(p+δ/3))) := by
  let v := p+δ/3
  have a : 0<v := by unfold v;positivity
  have e : 1-δ/v/3=p/v := by field_simp;unfold v;ring
  refine ⟨by positivity, (div_lt_iff₀ a).mpr (by unfold v;linarith),?_⟩
  change p*(δ/v)+p*(δ/v)^2/(2*(1-δ/v/3))-(δ/v)*(p+δ) = -(δ^2/(2*v))
  rw [e]
  field_simp
  ring

lemma Cylinder.bernstein (h : Cylinder μ Z s p) (sub : T⊆s) (ne : T.Nonempty)
    (hd : 0<δ) (z : ℝ) (fit : z*(2*(p+δ/3)) ≤ T.card*δ^2) :
    μ.prob (fun w => p+δ < fraction Z T w) ≤ exp (-z) := by
  have u := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ne)
  have restrict := μ.prob_le
    (A:=fun w => p+δ < fraction Z T w) (B:=fun w => (T.card:ℝ)*(p+δ) ≤ mass Z T w)
    (fun w e => (le_div_iff₀' u).mp e.le)
  refine restrict.trans ?_
  rcases h.lo.eq_or_lt with e|hp
  · subst p
    refine (h.cut sub (by norm_num : (0:ℝ) ≤ 3/2)
      (by simp [normalizer] : normalizer 0 (3/2) ≤ exp 0) _).trans ?_
    rw [exp_le_exp]
    have t := le_of_mul_le_mul_right (show z*(2/3)*δ ≤ (T.card:ℝ)*δ*δ by
      linarith only [fit]) hd
    linarith only [t]
  obtain ⟨a,b,c⟩ := quadratic hd hp
  refine (h.cut sub a (soft_upper hp.le a b) _).trans ?_
  rw [exp_le_exp,c,mul_neg,←mul_div_assoc,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  exact fit

lemma Cylinder.bernstein_down (h : Cylinder μ Z s p) (sub : T⊆s) (ne : T.Nonempty)
    (hd : 0≤δ) (z : ℝ) (fit : z*(2*p)≤T.card*δ^2) :
    μ.prob (fun w => fraction Z T w < p-δ) ≤ exp (-z) := by
  have u := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ne)
  rcases h.lo.eq_or_lt with e|hp
  · subst p
    have nn (w) : 0 ≤ fraction Z T w := by
      unfold fraction mass
      exact div_nonneg (sum_nonneg fun i _ => by unfold indicator;split <;> norm_num) u.le
    have zero : (fun w => fraction Z T w < 0-δ) = fun _ => False := by
      funext w
      exact propext (iff_false_intro (not_lt.mpr (le_trans (by linarith) (nn w))))
    rw [zero]
    simp [Law.prob,(exp_pos _).le]
  have r : 0≤δ/p := div_nonneg hd hp.le
  refine le_trans (μ.prob_le ?_)
    ((h.complement.cut sub r (soft_lower hp.le r) (1-p+δ)).trans ?_)
  · intro w a
    rw [opposite]
    have := (div_lt_iff₀' u).mp a
    linarith only [this]
  rw [exp_le_exp,show (1-p)*(δ/p)+p*(δ/p)^2/2-δ/p*(1-p+δ) = -(δ^2/(2*p)) by
    field_simp;ring,mul_neg,←mul_div_assoc,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  exact fit

lemma Cylinder.far (h : Cylinder μ Z s p) (sub : T⊆s) (ne : T.Nonempty) (hn : 0<n) :
    μ.prob (fun w => p+farRad n p T.card + farBias n T.card < fraction Z T w) ≤
      exp (-(85*(n:ℝ)/100)) ∧
    μ.prob (fun w => fraction Z T w < p-farRad n p T.card) ≤ exp (-(85*(n:ℝ)/100)) := by
  let z := 85*(n:ℝ)/100
  let a := farRad n p T.card
  let b := farBias n T.card
  have c := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ne)
  have p0 := h.lo
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 < b := by unfold b farBias;positivity
  have eq : (T.card:ℝ)*a^2 = 2*p*z := by
    unfold a farRad z
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ c.ne']
  have r : 3*(T.card:ℝ)*b=2*z := by
    unfold b farBias z
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨?_,h.bernstein_down sub ne a0 z (by linarith only [eq])⟩
  simp_rw [add_assoc p (farRad n p T.card)]
  apply h.bernstein sub ne (add_pos_of_nonneg_of_pos a0 b0)
  have l := mul_nonneg a0 (show 0≤z by unfold z;positivity)
  change z * (2 * (p + (a + b) / 3)) ≤ (T.card:ℝ)*(a+b)^2
  have rb : 3*(T.card:ℝ)*b*b=2*z*b := congrArg (· * b) r
  have ra : 3*(T.card:ℝ)*b*a=2*z*a := congrArg (· * a) r
  linarith only [eq, rb, ra, l]

end
end Furedi.Concentration
