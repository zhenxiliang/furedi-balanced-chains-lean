import RndDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Two-sided bounds for bounded centred real summands, including tests
whose coefficients are fixed by all colours on the opposite side. -/
namespace Furedi.Rnd
open Finset Real TestRounding
open scoped Classical
noncomputable section

variable {I X : Type} [Fintype I] [Fintype X]

/-- The elementary quadratic bound suffices even when one of the summands
is large on the scale of the exponential tilt. -/
theorem exp_bound (x : ℝ) : exp x ≤ x + exp (x^2) := by
  by_cases h : |x| ≤ 1
  · have a := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
    linarith [add_one_le_exp (x^2)]
  rcases lt_abs.mp (not_le.mp h) with h|h
  · have h' : x ≤ x^2 := by nlinarith
    linarith [exp_le_exp.mpr h']
  · have h' : x ≤ 0 := by linarith
    have k := exp_le_exp.mpr h'
    rw [exp_zero] at k
    nlinarith [add_one_le_exp (x^2)]

theorem mgf_single (p : Law X) (f : X → ℝ) {b : ℝ}
    (h0 : p.avg f = 0) (hb : ∀ x, |f x| ≤ b) (t : ℝ) :
    p.avg (fun x => exp (t * f x)) ≤ exp (t^2 * b^2) := by
  calc
    _ ≤ p.avg (fun x => t * f x + exp (t^2 * b^2)) := by
      apply p.avg_le
      intro x
      refine (exp_bound _).trans (add_le_add le_rfl (exp_le_exp.mpr ?_))
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by
        rw [←sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _) (sq_nonneg _)
    _ = _ := by rw [Law.avg_add,Law.avg_scale,h0,Law.avg_const,mul_zero,zero_add]

theorem mgf (p : I → Law X) (f : I → X → ℝ) (b : I → ℝ)
    (h0 : ∀ i, (p i).avg (f i) = 0) (hb : ∀ i x, |f i x| ≤ b i) (t : ℝ) :
    (joint p).avg (fun x => exp (t * ∑ i, f i (x i))) ≤ exp (t^2 * ∑ i, b i ^ 2) := by
  have fact : (joint p).avg (fun x => exp (t * ∑ i, f i (x i))) =
      ∏ i, (p i).avg (fun y => exp (t * f i y)) := by
    simp only [Law.avg, joint, mul_sum, exp_sum, ←prod_mul_distrib]
    exact (Fintype.prod_sum (fun i x => (p i).w x * exp (t * f i x))).symm
  rw [fact,mul_sum,exp_sum]
  exact prod_le_prod (fun i _ => sum_nonneg fun x _ =>
    mul_nonneg ((p i).nn _) (exp_pos _).le) fun i _ => mgf_single (p i) (f i) (h0 i) (hb i) t

private theorem one_tail (p : I → Law X) (f : I → X → ℝ) (b : I → ℝ)
    (h0 : ∀ i, (p i).avg (f i) = 0) (hb : ∀ i x, |f i x| ≤ b i)
    {t U ε : ℝ} (hU : 0 < U) (hs : ∑ i, b i ^ 2 ≤ U) (ht : |t| = ε/(2*U)) :
    (joint p).prob (fun x => |t| * ε ≤ t * ∑ i, f i (x i)) ≤
      exp (-(ε^2 / (4*U))) := by
  have hu : t^2 * (∑ i, b i ^ 2) ≤ -(ε^2 / (4*U)) + |t| * ε := by
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg t)).trans ?_
    rw [←sq_abs t,ht]
    exact le_of_eq (by field_simp; ring)
  apply le_of_mul_le_mul_right _ (exp_pos (|t| * ε))
  rw [← exp_add, mul_comm _ (exp (|t| * ε)), Law.prob, ←Law.avg_scale]
  refine le_trans ?_ ((mgf p f b h0 hb t).trans (exp_le_exp.mpr hu))
  apply Law.avg_le
  intro x
  dsimp only
  split
  · rw [mul_one,exp_le_exp]
    assumption
  · rw [mul_zero]
    exact (exp_pos _).le

theorem two_tails (p : I → Law X) (f : I → X → ℝ) (b : I → ℝ)
    (h0 : ∀ i, (p i).avg (f i) = 0) (hb : ∀ i x, |f i x| ≤ b i)
    {U ε : ℝ} (hU : 0 < U) (hs : ∑ i, b i ^ 2 ≤ U) (he : 0 < ε) :
    (joint p).prob (fun x => ε < |∑ i, f i (x i)|) ≤ 2 * exp (-(ε^2 / (4*U))) := by
  let t := ε/(2*U)
  have ht : 0 < t := by unfold t; positivity
  have l := one_tail p f b h0 hb hU hs (t := -t) (by rw [abs_neg,abs_of_pos ht])
  have r := one_tail p f b h0 hb hU hs (t := t) (abs_of_pos ht)
  rw [two_mul]
  apply le_trans _ (add_le_add l r)
  apply le_trans _ ((joint p).prob_union _ _)
  apply Law.prob_le
  intro x h
  rw [abs_neg,abs_of_pos ht,neg_mul,←mul_neg]
  rcases lt_abs.mp h with h|h
  · exact Or.inr (mul_le_mul_of_nonneg_left h.le ht.le)
  · exact Or.inl (mul_le_mul_of_nonneg_left (by linarith) ht.le)

/-- Resampling a fixed set of coordinates in one product sample from a second
independent sample leaves every test's mean unchanged. -/
theorem resample (p : I → Law X) (s : Finset I) (F : (I → X) → ℝ) :
    (joint p).avg F = (joint p).avg (fun x =>
      (joint p).avg (fun y => F (fun i => if i ∈ s then y i else x i))) := by
  let swap : (I → X) × (I → X) → (I → X) × (I → X) := fun z =>
    (fun i => if i ∈ s then z.2 i else z.1 i, fun i => if i ∈ s then z.1 i else z.2 i)
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [swap,h]
  let q := joint p
  let g := fun z : (I → X) × (I → X) => q.w z.1 * (q.w z.2 * F z.1)
  let h := fun z : (I → X) × (I → X) => q.w z.1 * (q.w z.2 * F (swap z).1)
  have point (z) : g (swap z) = h z := by
    have w : q.w (swap z).1 * q.w (swap z).2 = q.w z.1 * q.w z.2 := by
      change (∏ i, (p i).w ((swap z).1 i)) * (∏ i, (p i).w ((swap z).2 i)) =
        (∏ i, (p i).w (z.1 i)) * (∏ i, (p i).w (z.2 i))
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [swap,h,mul_comm]
    dsimp only [g,h]
    rw [←mul_assoc,w,mul_assoc]
  have eq : ∑ z, g z = ∑ z, h z := by
    rw [← Equiv.sum_comp (inv.toPerm swap) g]
    exact sum_congr rfl fun z _ => point z
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  simp only [g,h,←mul_sum,←sum_mul,q.total,one_mul] at eq
  exact eq

theorem tail_power {n : ℕ} (hn : 2 ≤ n)
    {U ε : ℝ} (hU : 0 < U) (hz : 1000 * log n * U ≤ ε^2) :
    2 * exp (-(ε^2 / (4*U))) ≤ 1/(n:ℝ)^200 := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have z : (↑(201:ℕ):ℝ) * log n ≤ ε^2 / (4*U) := by
    rw [le_div_iff₀ (by positivity)]
    norm_num
    linarith only [hz, mul_pos (log_pos (by linarith : 1 < (n:ℝ))) hU]
  refine (mul_le_mul h (exp_le_exp.mpr (neg_le_neg z)) (exp_pos _).le np.le).trans ?_
  rw [exp_neg,exp_nat_mul,exp_log np,show 201 = 200 + 1 by rfl,pow_succ]
  exact le_of_eq (by field_simp; ring)

/-- Conditional Hoeffding inequality. For any fixed outside colouring, the
test may be described by a different list of centred summands. -/
theorem conditional {n : ℕ} (hn : 2 ≤ n) (p : I → Law X) (s : Finset I)
    (F : (I → X) → ℝ) (f : (I → X) → I → X → ℝ) (b : I → ℝ)
    (hf : ∀ x y : I → X, F (fun i => if i ∈ s then y i else x i) = ∑ i, f x i (y i))
    (h0 : ∀ x i, (p i).avg (f x i) = 0) (hb : ∀ x i a, |f x i a| ≤ b i)
    {U ε : ℝ} (hU : 0 < U) (hs : ∑ i, b i ^ 2 ≤ U)
    (he : 0 < ε) (hz : 1000 * log n * U ≤ ε^2) :
    (joint p).prob (fun x => ε < |F x|) ≤ 1/(n:ℝ)^200 := by
  unfold Law.prob
  rw [resample p s, ← (joint p).avg_const (1/(n:ℝ)^200)]
  apply Law.avg_le
  intro x
  simp only [hf]
  exact (two_tails p (f x) b (h0 x) (hb x) hU hs he).trans (tail_power hn hU hz)

theorem conditional_linear {n : ℕ} (hn : 2 ≤ n) (p : I → Law X) (s : Finset I)
    (F : (I → X) → ℝ) (c : (I → X) → I → ℝ) (b : I → X → ℝ) (B : I → ℝ)
    (hf : ∀ x y : I → X, F (fun i => if i ∈ s then y i else x i) =
      ∑ i, c x i * (b i (y i) - 1))
    (h0 : ∀ i, (p i).avg (b i) = 1)
    (hb : ∀ x i a, |c x i * (b i a - 1)| ≤ B i)
    {U ε : ℝ} (hU : 0 < U) (hs : ∑ i, B i ^ 2 ≤ U)
    (he : 0 < ε) (hz : 1000 * log n * U ≤ ε^2) :
    (joint p).prob (fun x => ε < |F x|) ≤ 1/(n:ℝ)^200 := by
  refine conditional hn p s F (fun x i a => c x i * (b i a - 1)) B hf ?_ hb hU hs he hz
  intro x i
  simp only [sub_eq_add_neg,Law.avg_scale,Law.avg_add,Law.avg_const,h0]
  ring

end
end Furedi.Rnd
