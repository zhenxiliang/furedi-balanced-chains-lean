import NCBase

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

def normalizer (p t : ℝ) := 1-p+p*exp t

lemma norm_pos (hp : 0≤p) (hu : p≤1) (t : ℝ) : 0<normalizer p t := by
  unfold normalizer
  rcases eq_or_lt_of_le hu with rfl|h
  · simp [exp_pos]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hp (exp_pos _).le)

lemma norm_diff (p t : ℝ) :
    HasDerivAt (normalizer p) (p*exp t) t := by
  simpa only [normalizer,zero_add] using
    (hasDerivAt_const t (1-p)).add ((hasDerivAt_exp t).const_mul p)

def slope (p t : ℝ) := p*exp t / normalizer p t

lemma slope_diff (hp : 0≤p) (hu : p≤1) (t : ℝ) :
    HasDerivAt (slope p) (slope p t * (1-slope p t)) t := by
  have h := (norm_pos hp hu t).ne'
  have a := ((hasDerivAt_exp t).const_mul p).div (norm_diff p t) h
  unfold slope
  exact a.congr_deriv (by field_simp;ring)

lemma slope_bound (hp : 0≤p) (hu : p≤1) (ht : 0≤t) : slope p t ≤ p+t/4 := by
  let g := fun x : ℝ => x/4 - slope p x
  let d := fun x : ℝ => 1/4 - slope p x*(1-slope p x)
  have deriv (x : ℝ) : HasDerivAt g (d x) x :=
    ((hasDerivAt_id' x).div_const 4).sub (slope_diff hp hu x)
  have mono : Monotone g := monotone_of_hasDerivAt_nonneg deriv
    (fun x => by dsimp [d];nlinarith [sq_nonneg (slope p x-1/2)])
  have v := mono ht
  have z : slope p 0 = p := by
    unfold slope normalizer
    rw [exp_zero,mul_one,sub_add_cancel,div_one]
  dsimp only [g] at v
  rw [z] at v
  linarith

lemma hoeffding (hp : 0≤p) (hu : p≤1) (ht : 0≤t) :
    normalizer p t ≤ exp (p*t+t^2/8) := by
  let g := fun x : ℝ => p*x + x^2/8 - log (normalizer p x)
  let d := fun x : ℝ => p+x/4 - slope p x
  have deriv (x : ℝ) : HasDerivAt g (d x) x := by
    have a := (((hasDerivAt_id' x).const_mul p).add
      (((hasDerivAt_id' x).pow 2).div_const 8)).sub
      ((norm_diff p x).log (norm_pos hp hu x).ne')
    exact a.congr_deriv (by dsimp [d,slope];ring)
  have mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (deriv x).hasDerivWithinAt)
    intro x h
    exact sub_nonneg.mpr (slope_bound hp hu (interior_subset h))
  have v := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have e : g 0 = 0 := by
    dsimp [g,normalizer]
    rw [exp_zero,mul_one,sub_add_cancel,log_one]
    norm_num
  rw [e] at v
  rw [←Real.log_le_log_iff (norm_pos hp hu t) (Real.exp_pos _),log_exp]
  exact sub_nonneg.mp v

lemma Cylinder.mgf (h : Cylinder μ Z s p) (sub : T⊆s) (ht : 0≤t) :
    μ.avg (fun w => exp (t*mass Z T w)) ≤ (normalizer p t)^T.card := by
  have fit : 0≤exp t-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have eq : (fun w => exp (t*mass Z T w)) =
      (fun w => ∏ i∈T, ((exp t-1)*indicator (Z w i)+1)) := by
    funext w
    rw [mass,mul_sum,Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    by_cases e : Z w i <;> simp [indicator,e]
  rw [eq]
  convert h.product sub (exp t-1) 1 fit zero_le_one using 2
  unfold normalizer
  ring

end
end Furedi.Concentration
