import FNoise
import DetProb

/-! A single local success predicate per vertex, central pair and pair of
nonempty blocks. A full rank may also be one of the two tested blocks. -/
open BooleanExtensions Finset TestRounding
open scoped Classical
noncomputable section
namespace Furedi
set_option maxHeartbeats 1600000

variable {n r : ℕ} {x : Cube n} {p q : ℝ}

/-- Normalized characteristic function, set to one off the graph. -/
def ampl (r : ℕ) (p q : ℝ) (S : Finset (Cube n)) (x : Cube n) :=
  if x ∈ nodes n r then mark S x / slot r p q x else 1

def Safe (r : ℕ) (p q : ℝ) (S : Finset (Cube n)) (x : Cube n) : Prop :=
  Det.GoodAt r p q S x ∧ (x ∈ nodes n r → Good r (ampl r p q S) x)

theorem safe_congr {S T : Finset (Cube n)}
    (h : ∀ v ∈ ball x 7, v ∈ S ↔ v ∈ T) :
    Safe r p q S x ↔ Safe r p q T x := by
  have e : ∀ y ∈ ball x 7, ampl r p q S y = ampl r p q T y := by
    intro y hy
    simp only [ampl,mark,h y hy]
  rw [Safe,Safe,Det.goodAt_congr h,good_congr (r:=r) e]

theorem slot_left (h : x.card = r) (p q : ℝ) : slot r p q x = p := if_pos h
theorem slot_right (h : x.card = r+1) (p q : ℝ) : slot r p q x = q := by simp [slot,h]

theorem ampl_left (h : x.card = r) (p q : ℝ) (S : Finset (Cube n)) :
    ampl r p q S x = mark S x / p := by simp [ampl,slot,h]
theorem ampl_right (h : x.card = r+1) (p q : ℝ) (S : Finset (Cube n)) :
    ampl r p q S x = mark S x / q := by simp [ampl,slot,h]

theorem ampl_bound (hn : U.Big n) (hp : eta n ≤ p) (hq : eta n ≤ q)
    (S : Finset (Cube n)) (x) : 0 ≤ ampl r p q S x ∧ ampl r p q S x ≤ invEta n := by
  have ps : eta n ≤ slot r p q x := by unfold slot;split <;> assumption
  have t := hn.e_pos.trans_le ps
  unfold ampl mark
  split_ifs
  · exact ⟨by positivity, inv_of_eta hn ps⟩
  · rw [zero_div];exact ⟨le_rfl,(inv_pos hn).le⟩
  · exact ⟨by norm_num, inv_ge hn⟩

section
variable {X : Type} [Fintype X] (μ : Cube n → Law X)
    (A : Cube n → X → Prop)

def coeff (r : ℕ) (p q : ℝ) (i : Cube n) (a : X) :=
  if i ∈ nodes n r then (if A i a then 1 else 0) / slot r p q i else 1

theorem coeff_total (hn : U.Big n) (hp : eta n ≤ p) (hq : eta n ≤ q)
    (lp : ∀ v ∈ lev n r, (μ v).prob (A v) = p)
    (lq : ∀ v ∈ lev n (r+1), (μ v).prob (A v) = q) (i) :
    (μ i).avg (coeff A r p q i) = 1 := by
  by_cases h : i ∈ nodes n r
  · have e : (μ i).prob (A i) = slot r p q i := by
      rcases in_nodes.mp h with g|g
      · rw [slot_left g]; exact lp _ (in_lev.mpr g)
      rw [slot_right g]; exact lq _ (in_lev.mpr g)
    have pos : 0 < slot r p q i :=
      hn.e_pos.trans_le (by unfold slot;split <;> assumption)
    simp only [Law.avg,coeff,if_pos h,← mul_div_assoc,← sum_div]
    exact (congrArg (· / slot r p q i) e).trans (div_self pos.ne')
  have eq : coeff A r p q i = fun _ => 1 := by funext a;simp [coeff,h]
  rw [eq,Law.avg_const]

omit [Fintype X] in
theorem coeff_amp (r) (p q) (c : Cube n → X) :
    sample (coeff A r p q) c = ampl r p q (univ.filter fun v => A v (c v)) := by
  funext v
  simp [sample,coeff,ampl,mark]

theorem prob_good (hn : U.Big n) (hr : Central n r) (hx : x ∈ nodes n r)
    (hp : eta n ≤ p) (hq : eta n ≤ q)
    (lp : ∀ v ∈ lev n r, (μ v).prob (A v) = p)
    (lq : ∀ v ∈ lev n (r+1), (μ v).prob (A v) = q) :
    (joint μ).prob (fun c => ¬Good r (ampl r p q (univ.filter fun v => A v (c v))) x)
      ≤ 4/(n:ℝ)^200 := by
  let b := coeff A r p q
  have e (i) := coeff_total μ A hn hp hq lp lq i
  have bound (i : Cube n) (a : X) : 0 ≤ b i a ∧ b i a ≤ invEta n := by
    have l : b i a = ampl r p q (univ.filter fun v => A v a) i := by
      simp [b,coeff,ampl,mark]
    rw [l]; exact ampl_bound hn hp hq _ _
  let T : Finset ℕ := Icc 1 3
  let B := fun t c => |smooth r t (error r (sample b c)) x| ≤ tol n t
  have badt (t : ℕ) (h : t ∈ T) :
      (joint μ).prob (fun c => ¬B t c) ≤ 1/(n:ℝ)^200 := by
    have a := mem_Icc.mp h
    simpa only [B,not_le] using drift_prob hn hr hx μ b e bound a.1 a.2
  have w := Det.prob_all (joint μ) T B badt
  have ct : T.card=3 := by decide +kernel
  rw [ct,Nat.cast_ofNat] at w
  have v := first_prob hn hr hx μ b e bound
  apply le_trans _ (show 1/(n:ℝ)^200+3*(1/(n:ℝ)^200) ≤ 4/(n:ℝ)^200 by
    apply le_of_eq;ring)
  apply le_trans _ (add_le_add v w)
  apply le_trans _ (Law.prob_union _ _ _)
  apply Law.prob_le
  intro c h
  rw [← coeff_amp A r p q c] at h
  apply Classical.byContradiction
  intro e
  exact h ⟨le_of_not_gt (fun g => e (Or.inl g)), fun t l u =>
    (not_not.mp (fun z => e (Or.inr z))) t (mem_Icc.mpr ⟨l,u⟩)⟩

theorem safe_prob (hn : U.Big n) (hr : Central n r)
    (hp : eta n ≤ p) (hq : eta n ≤ q)
    (lp : ∀ v ∈ lev n r, (μ v).prob (A v) = p)
    (lq : ∀ v ∈ lev n (r+1), (μ v).prob (A v) = q) (x : Cube n) :
    (joint μ).prob (fun c => ¬Safe r p q (univ.filter fun v => A v (c v)) x) ≤
      1/(n:ℝ)^180 := by
  have u := Det.goodAt_prob hn hr.first hr.last hp hq μ A lp lq x
  have a : (100:ℝ) ≤ n := by linarith [hn.real]
  have np := hn.pos
  have h : ((n:ℝ)^3 + 33*n)/(n:ℝ)^200 + 4/(n:ℝ)^200 ≤ 1/(n:ℝ)^180 := by
    rw [← add_div,show 200=20+180 by rfl,pow_add,← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity),one_mul]
    have l : (n:ℝ)^4 ≤ (n:ℝ)^20 := pow_le_pow_right₀ (by linarith) (by decide)
    apply le_trans _ l
    nlinarith [mul_nonneg (by linarith : 0 ≤ (n:ℝ)-100) (pow_nonneg np.le 3),
      pow_le_pow_right₀ (by linarith : 1 ≤ (n:ℝ)) (by decide : 1 ≤ 3)]
  apply le_trans _ h
  by_cases e : x ∈ nodes n r
  · apply le_trans _ (add_le_add u (prob_good μ A hn hr e hp hq lp lq))
    apply le_trans _ (Law.prob_union _ _ _)
    apply Law.prob_le
    intro c bad
    exact not_and_or.mp (fun good => bad ⟨good.1,fun _ => good.2⟩)
  · apply le_trans _ (u.trans (le_add_of_nonneg_right (by positivity)))
    exact Law.prob_le _ fun c bad a => bad ⟨a,fun h => (e h).elim⟩
end
end Furedi
