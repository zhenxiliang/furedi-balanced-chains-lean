import NCTail

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

lemma monotone_zero {g d : ℝ → ℝ}
    (der : ∀ x, HasDerivAt g (d x) x)
    (non : ∀ x, 0≤x → 0≤d x) (h : 0≤t) : g 0 ≤ g t := by
  have hi : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
      (fun x _ => (der x).hasDerivWithinAt)
      (fun x m => non x (interior_subset m))
  exact hi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

lemma exp_left (ht : 0≤t) : exp (-t) ≤ 1-t+t^2/2 := by
  let g (x : ℝ) := 1-x+x^2/2-exp (-x)
  let d (x : ℝ) := -1+x+exp (-x)
  have diff (x) : HasDerivAt g (d x) x := by
    have z := hasDerivAt_id' x
    have e := (((hasDerivAt_const x (1:ℝ)).sub z).add
      ((z.pow 2).div_const 2)).sub z.neg.exp
    exact e.congr_deriv (by dsimp [d];ring)
  have non (x) (_ : 0≤x) : 0≤d x := by
    unfold d
    linarith [add_one_le_exp (-x)]
  have := monotone_zero diff non ht
  dsimp [g] at this
  linarith [exp_zero]

lemma next_upper (ht : 0≤t) : 0≤2+t+(t-2)*exp t := by
  let g (x : ℝ) := 2+x+(x-2)*exp x
  let d (x : ℝ) := 1+(x-1)*exp x
  have diff (x) : HasDerivAt g (d x) x := by
    have z := hasDerivAt_id' x
    have e := ((hasDerivAt_const x (2:ℝ)).add z).add
      ((z.sub_const 2).mul (hasDerivAt_exp x))
    exact e.congr_deriv (by dsimp [d];ring)
  have non (x) (_ : 0≤x) : 0≤d x := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [←exp_add,neg_add_cancel,exp_zero] at h
    unfold d;linarith
  have := monotone_zero diff non ht
  dsimp [g] at this
  linarith [exp_zero]

lemma exp_right (ht : 0≤t) (lt : t<3) :
    exp t ≤ 1+t+t^2/(2*(1-t/3)) := by
  let g (x : ℝ) := 3+2*x+x^2/2-(3-x)*exp x
  let d (x : ℝ) := 2+x+(x-2)*exp x
  have diff (x) : HasDerivAt g (d x) x := by
    have z := hasDerivAt_id' x
    have e := (((hasDerivAt_const x (3:ℝ)).add (z.const_mul 2)).add
      ((z.pow 2).div_const 2)).sub
      (((hasDerivAt_const x (3:ℝ)).sub z).mul (hasDerivAt_exp x))
    exact e.congr_deriv (by dsimp [d];ring)
  have v := monotone_zero diff (fun _ k => next_upper k) ht
  dsimp [g] at v
  rw [←sub_le_iff_le_add',le_div_iff₀ (by linarith : 0<2*(1-t/3))]
  linarith [exp_zero]

lemma soft_upper (hp : 0≤p) (ht : 0≤t) (lt : t<3) :
    normalizer p t ≤ exp (p*t+p*t^2/(2*(1-t/3))) := by
  apply le_trans _ (add_one_le_exp _)
  unfold normalizer
  rw [mul_div_assoc p]
  linarith only [mul_le_mul_of_nonneg_left (exp_right ht lt) hp]

lemma soft_lower (hp : 0≤p) (ht : 0≤t) :
    normalizer (1-p) t ≤ exp ((1-p)*t+p*t^2/2) := by
  have h : exp (-t) * normalizer (1-p) t ≤ exp (-p*t+p*t^2/2) := by
    apply le_trans _ (add_one_le_exp _)
    have v : exp (-t) * exp t = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
    unfold normalizer
    linarith only [mul_le_mul_of_nonneg_left (exp_left ht) hp,v,congrArg (p*·) v]
  apply le_of_mul_le_mul_left _ (exp_pos (-t))
  rw [←exp_add]
  exact h.trans_eq (congrArg exp (by ring))

end
end Furedi.Concentration
