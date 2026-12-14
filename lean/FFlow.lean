import FVar
import FNoise

/-!
# A dual estimate for the signed discrepancy

We test against a real potential on the two levels. Three discrete
integration-by-parts steps leave a mean-zero function of size tiny/n,
to which the permutation inequality in FVar applies.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
set_option maxHeartbeats 1200000
variable {n r : ℕ} {b : Cube n → ℝ}

def moment (r : ℕ) (f g : Cube n → ℝ) (t : ℕ) : ℝ :=
  ∑ x ∈ nodes n r, deg r x * smooth r t f x * g x

theorem laplace (hr : r < n) (f g : Cube n → ℝ) (t : ℕ) :
    moment r f g t - moment r f g (t+1) =
    ∑ e ∈ edges n r, (smooth r t f e.1 - smooth r t f e.2) * (g e.1 - g e.2) := by
  unfold moment
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ ((directed_sum r
    (fun x y => (smooth r t f x - smooth r t f y)*g x)).trans ?_)
  · apply sum_congr rfl
    intro x hx
    rw [smooth_weight hr hx,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold deg
    ring
  apply sum_congr rfl
  intro e _
  ring

theorem smooth_sum (hr : r < n) (f : Cube n → ℝ) (t : ℕ) :
    ∑ x ∈ nodes n r, deg r x * smooth r t f x =
      ∑ x ∈ nodes n r, deg r x * f x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := laplace hr f (fun _ => 1) t
    simp only [moment,sub_self,mul_zero,sum_const_zero,mul_one] at h
    exact (sub_eq_zero.mp h).symm.trans ih

def cost (r : ℕ) (b g : Cube n → ℝ) : ℝ :=
  ∑ e ∈ edges n r, (1 + b e.1 + b e.2) * |g e.1 - g e.2|

theorem edge_nn {e : Cube n × Cube n} (he : e ∈ edges n r)
    (hb : ∀ x ∈ nodes n r, 0 ≤ b x) :
    0 ≤ b e.1 ∧ 0 ≤ b e.2 :=
  ⟨hb _ (in_nodes.mpr (.inl (in_edges.mp he).1)),
    hb _ (in_nodes.mpr (.inr (in_edges.mp he).2.1))⟩

theorem variation_le (hb : ∀ x ∈ nodes n r, 0 ≤ b x) (g : Cube n → ℝ) :
    variation r g ≤ cost r b g := by
  apply sum_le_sum
  intro e he
  obtain ⟨l,u⟩ := edge_nn he hb
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)

theorem error_small (hb : ∀ x ∈ nodes n r, 0 ≤ b x)
    (hg : ∀ x ∈ nodes n r, Good r b x) (t : ℕ) (ht : t ≤ 2)
    (x : Cube n) (hx : x ∈ nodes n r) :
    |smooth r t (error r b) x| ≤ (1+b x) * tiny := by
  have h := hb x hx
  have a := tiny_pos
  by_cases z : t = 0
  · have eq : |factor r b x| = b x := by
      unfold factor
      split <;> simp [abs_of_nonneg h]
    rw [z,smooth_zero,error,abs_mul,eq]
    exact mul_le_mul (by linarith) (hg x hx).1 (abs_nonneg _) (by linarith)
  have e := (hg x hx).2 t (by omega) (by omega)
  rw [tol,if_neg (by omega : t ≠ 3)] at e
  exact e.trans (le_mul_of_one_le_left a.le (by linarith))

theorem step_bound (hr : r < n) (hb : ∀ x ∈ nodes n r, 0 ≤ b x)
    (hg : ∀ x ∈ nodes n r, Good r b x) (g : Cube n → ℝ) (t : ℕ) (ht : t ≤ 2) :
    |moment r (error r b) g t - moment r (error r b) g (t+1)| ≤
      2 * tiny * cost r b g := by
  rw [laplace hr,cost,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he
  rw [abs_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  obtain ⟨hx,hy,_⟩ := in_edges.mp he
  have a := error_small hb hg t ht _ (in_nodes.mpr (.inl hx))
  have c := error_small hb hg t ht _ (in_nodes.mpr (.inr hy))
  obtain ⟨l,u⟩ := edge_nn he hb
  apply (abs_sub _ _).trans
  linarith only [a,c,mul_nonneg tiny_pos.le l,mul_nonneg tiny_pos.le u]

theorem flow_bound (hr : r < n) (hb : ∀ x ∈ nodes n r, 0 ≤ b x)
    (hg : ∀ x ∈ nodes n r, Good r b x)
    (zero : ∑ x ∈ nodes n r, deg r x * error r b x = 0) (g : Cube n → ℝ) :
    |∑ x ∈ nodes n r, deg r x * error r b x * g x| ≤
      8 * tiny * cost r b g := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hr)
  have h : |moment r (error r b) g 3| ≤ 2 * tiny * cost r b g := by
    have last := signed_bound hr (smooth r 3 (error r b)) g
      ((smooth_sum hr _ 3).trans zero) (div_nonneg tiny_pos.le np.le)
      (fun x hx => by simpa only [tol,if_true] using (hg x hx).2 3 (by decide) (by decide))
    rw [show (2:ℝ)*n*(tiny/n)=2*tiny by field_simp;ring] at last
    exact last.trans (mul_le_mul_of_nonneg_left (variation_le hb g)
      (mul_nonneg (by norm_num) tiny_pos.le))
  have a := step_bound hr hb hg g 0 (by decide)
  have c := step_bound hr hb hg g 1 (by decide)
  have d := step_bound hr hb hg g 2 (by decide)
  have res : |moment r (error r b) g 0| ≤ 8 * tiny * cost r b g := by
    norm_num only [Nat.reduceAdd] at a c d
    rw [abs_le] at h a c d ⊢
    constructor <;> linarith
  simpa only [moment,smooth_zero] using res
end Furedi
