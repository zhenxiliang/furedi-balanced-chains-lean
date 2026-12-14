import NCTilt

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

lemma Cylinder.cut (h : Cylinder μ Z s p) (sub : T⊆s) (ht : 0≤t)
    (hx : normalizer p t ≤ exp x) (y : ℝ) :
    μ.prob (fun w => T.card*y ≤ mass Z T w) ≤ exp (T.card * (x-t*y)) := by
  apply le_of_mul_le_mul_left _ (exp_pos (t*(T.card*y)))
  rw [←exp_add,show t*(T.card*y)+T.card*(x-t*y)=(T.card:ℝ)*x by ring,
    exp_nat_mul,Law.prob,←Law.avg_scale]
  refine le_trans ?_ ((h.mgf sub ht).trans
    (pow_le_pow_left₀ (norm_pos h.lo h.hi t).le hx _))
  apply Law.avg_le
  intro w
  dsimp only
  split
  · next a => rw [mul_one];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left a ht)
  rw [mul_zero]
  exact (exp_pos _).le

lemma Cylinder.upper (h : Cylinder μ Z s p) (sub : T⊆s) (hd : 0≤δ) :
    μ.prob (fun w => (T.card:ℝ)*(p+δ) ≤ mass Z T w) ≤ exp (-2*T.card*δ^2) := by
  refine (h.cut sub (show 0≤4*δ by positivity)
    (hoeffding h.lo h.hi (by positivity)) (p+δ)).trans_eq ?_
  congr 1
  ring

lemma Cylinder.lower (h : Cylinder μ Z s p) (sub : T⊆s) (hd : 0≤δ) :
    μ.prob (fun w => mass Z T w ≤ (T.card:ℝ)*(p-δ)) ≤ exp (-2*T.card*δ^2) := by
  refine le_trans (μ.prob_le ?_) (h.complement.upper sub hd)
  intro w a
  rw [opposite]
  linarith only [a]

lemma Cylinder.average_up (h : Cylinder μ Z s p) (sub : T⊆s) (ne : T.Nonempty)
    (hd : 0≤δ) : μ.prob (fun w => p+δ ≤ fraction Z T w) ≤ exp (-2*T.card*δ^2) := by
  have c := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ne)
  exact (μ.prob_le fun w a => (le_div_iff₀' c).mp a).trans (h.upper sub hd)

lemma Cylinder.average_down (h : Cylinder μ Z s p) (sub : T⊆s) (ne : T.Nonempty)
    (hd : 0≤δ) : μ.prob (fun w => fraction Z T w ≤ p-δ) ≤ exp (-2*T.card*δ^2) := by
  have c := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ne)
  exact (μ.prob_le fun w a => (div_le_iff₀' c).mp a).trans (h.lower sub hd)

lemma Cylinder.two_sided (h : Cylinder μ Z s p) (sub : T⊆s) (ne : T.Nonempty)
    (hd : 0≤δ) :
    μ.prob (fun w => δ ≤ |fraction Z T w-p|) ≤ 2*exp (-2*T.card*δ^2) := by
  rw [two_mul]
  refine le_trans (μ.prob_le ?_) ((μ.prob_union _ _).trans
    (add_le_add (h.average_up sub ne hd) (h.average_down sub ne hd)))
  intro w a
  rcases le_total p (fraction Z T w) with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at a
    left;linarith only [a]
  rw [abs_of_nonpos (sub_nonpos.mpr e)] at a
  right;linarith only [a]

end
end Furedi.Concentration
