import UWindow

/-! Split K into P and Q. Only the counts in Q are further separated
into the penultimate and final layers by taking an initial segment G. -/
noncomputable section
namespace Furedi.U.Window
variable [Target]

variable {u : ℝ} {n i j l : ℕ}
variable (q : Window n l u)

lemma middle (hj : j ≤ n) (ha : q.a ≤ j) (hb : j+1 ≤ q.b) : Middle n j := by
  apply q.plan.big.middle hj
  · by_contra! hf
    have h := q.plan.K_mono (show q.a ≤ j+1 by omega) (by omega)
    rw [q.plan.K_front hf] at h
    linarith [q.start.1,w_pos n]
  · by_contra! ht
    have h := q.plan.K_mono (show j ≤ q.b by omega) q.top
    rw [q.plan.K_back ht] at h
    have he := q.finish.1
    rw [q.plan.K_back (by linarith [w_pos n] : S n (n+1)-S n (n+1) ≤ w n/1000)] at he
    linarith only [h,he,ht,w_pos n]

lemma Δsum (j : ℕ) : Δ q.P j + Δ q.Q j = Δ (K n l u) j := by unfold Δ Q; ring

lemma early (ha : j+1 ≤ q.a) : Δ q.P j = Δ (K n l u) j ∧ Δ q.Q j = 0 := by
  simp [Δ,Q,q.P_early ha,q.P_early (by omega : j ≤ q.a)]

lemma late (hb : q.b ≤ j) : Δ q.P j = 0 ∧ Δ q.Q j = Δ (K n l u) j := by
  unfold Δ Q
  rw [q.P_late hb,q.P_late (by omega : q.b ≤ j+1)]
  constructor <;> ring

lemma middle_lower (hj : j ≤ n) (ha : q.a ≤ j) (hb : j+1 ≤ q.b) :
    eta n*x n j ≤ Δ q.P j ∧ eta n*x n j ≤ Δ q.Q j := by
  have hm := q.middle hj ha hb
  have hk : 0 < K n l u j := by
    linarith only [q.plan.K_mono ha (by omega),q.start.1,w_pos n]
  have h1 := q.plan.K_large hj hm hk
  have h2 := q.plan.big.mid_size hm
  have h3 := mul_le_mul_of_nonneg_right q.plan.big.e_le (x_nonneg n j)
  have h4 : 0 ≤ Δ (K n l u) j := by linarith [x_nonneg n j]
  have h5 := mul_le_mul_of_nonneg_right q.slope_bounds.1 h4
  have h6 := mul_le_mul_of_nonneg_right q.slope_bounds.2 h4
  have hd : q.line (j+1)-q.line j = q.slope*Δ (K n l u) j := by unfold line Δ; ring
  have he : q.slope*Δ (K n l u) j - 1 ≤ Δ q.P j ∧
      Δ q.P j ≤ q.slope*Δ (K n l u) j + 1 := by
    rw [show Δ q.P j = q.P (j+1)-q.P j by rfl,q.P_middle (by omega : q.a ≤ j+1) hb,q.P_middle ha (by omega)]
    constructor <;> linarith only [hd,Int.floor_le (q.line j),Int.lt_floor_add_one (q.line j),
      Int.floor_le (q.line (j+1)),Int.lt_floor_add_one (q.line (j+1))]
  constructor <;> linarith only [h1,h2,h3,h5,h6,he.1,he.2,q.Δsum j]

lemma chunks (hj : j ≤ n) :
    Chunk (eta n*x n j) (Δ q.P j) ∧ Chunk (eta n*x n j) (Δ q.Q j) := by
  by_cases ha : j+1 ≤ q.a
  · rw [(q.early ha).1,(q.early ha).2]
    exact ⟨(q.plan.K_step hj).1,Or.inl rfl⟩
  by_cases hb : q.b ≤ j
  · rw [(q.late hb).1,(q.late hb).2]
    exact ⟨Or.inl rfl,(q.plan.K_step hj).1⟩
  obtain ⟨h1,h2⟩ := q.middle_lower hj (by omega) (by omega)
  exact ⟨Or.inr h1,Or.inr h2⟩

lemma Δnn (hj : j ≤ n) : 0 ≤ Δ q.P j ∧ 0 ≤ Δ q.Q j := by
  have he := mul_nonneg q.plan.big.e_pos.le (x_nonneg n j)
  exact ⟨(q.chunks hj).1.nn he,(q.chunks hj).2.nn he⟩

lemma PQ_mono (hij : i ≤ j) (hj : j ≤ n+1) : q.P i ≤ q.P j ∧ q.Q i ≤ q.Q j := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ j hij ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    obtain ⟨h3,h4⟩ := q.Δnn (show j ≤ n by omega)
    exact ⟨h1.trans (sub_nonneg.mp h3),h2.trans (sub_nonneg.mp h4)⟩

lemma G_diff (hj : j ≤ n) : 0 ≤ Δ q.G j ∧ Δ q.G j ≤ Δ q.Q j := by
  have h := (q.Δnn hj).2
  have hq : q.Q j ≤ q.Q (j+1) := sub_nonneg.mp h
  unfold Δ G
  refine ⟨sub_nonneg.mpr (min_le_min_right _ hq),?_⟩
  rcases le_total (q.Q j) (w n-q.Z) with hl|hr
  · rw [min_eq_left hl]
    linarith only [min_le_left (q.Q (j+1)) (w n-q.Z)]
  · rw [min_eq_right hr,min_eq_right (hr.trans hq),sub_self]
    exact h

lemma next (hj : j ≤ n) : q.P (j+1)+q.G (j+1) ≤ F n u j (l-1) := by
  have hp := (q.PQ_mono (show j+1 ≤ n+1 by omega) le_rfl).1
  rw [q.P_end] at hp
  apply le_trans _ (q.plan.next hj)
  refine le_min ?_ ?_
  · have h := min_le_left (q.Q (j+1)) (w n-q.Z)
    change q.G (j+1) ≤ K n l u (j+1)-q.P (j+1) at h
    linarith only [h]
  · have h : q.G (j+1) ≤ w n-q.Z := min_le_right _ _
    linarith only [h,hp]

lemma line_gap (ha : q.a ≤ i) (hb : i ≤ q.b) : K n l u i + w n/9 - 1 ≤ 2*q.line i := by
  have hk1 := q.plan.K_mono ha (hb.trans q.top)
  have hk2 := q.plan.K_mono hb q.top
  by_cases h : 1 ≤ 2*q.slope
  · have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hk1)
    unfold line
    linarith only [hh,q.start.1]
  · have hh := mul_le_mul_of_nonneg_right (le_of_not_ge h) (sub_nonneg.mpr hk2)
    have he := q.line_end
    unfold line at he ⊢
    linarith only [hh,he,q.half.2,q.finish.1]

lemma last (hj : j ≤ n) : q.H (j+1) ≤ q.P j := by
  have hp := (q.PQ_mono (Nat.zero_le j) (by omega)).1
  rw [q.P_start] at hp
  have hq := (q.PQ_mono (Nat.zero_le (j+1)) (by omega)).2
  rw [q.Q_start] at hq
  have hg : 0 ≤ q.G (j+1) := le_min hq (sub_nonneg.mpr q.Z_bounds.1)
  by_cases ha : j+1 ≤ q.a
  · have hz : q.Q (j+1) = 0 := by rw [Q,q.P_early ha,sub_self]
    unfold H
    linarith only [hp,hz,hg]
  by_cases hb : q.b ≤ j
  · have h := (q.PQ_mono (show j+1 ≤ n+1 by omega) le_rfl).2
    rw [q.Q_end] at h
    rw [H,q.P_late hb,G]
    rcases min_choice (q.Q (j+1)) (w n-q.Z) with e|e
    · rw [e,sub_self]
      linarith only [hp,q.P_late hb]
    · rw [e]
      linarith only [h,q.Z_bounds.2]
  have ha' : q.a ≤ j := by omega
  have hb' : j+1 ≤ q.b := by omega
  have hp' := (q.PQ_mono (Nat.le_succ j) (by omega)).1
  have hk : 0 < K n l u (j+1) := by
    linarith only [q.plan.K_mono (show q.a ≤ j+1 by omega) (by omega), q.start.1,w_pos n]
  have hd := (q.plan.K_step hj).2.trans (q.plan.K_tail hj hk)
  have he : q.line j < q.P j + 1 := by
    rw [q.P_middle ha' (by omega)]
    exact Int.lt_floor_add_one _
  unfold Δ at hd
  rw [H,Q]
  linarith only [q.line_gap ha' (by omega),hp',hg,hd,he,q.plan.big.w_large]

end Furedi.U.Window
