import UIntegral

/-! Strict rank separation for all the full positions and for the step
from the last full position into the remainder. -/
open Finset
noncomputable section
namespace Furedi.U
variable [Target]

variable {u : ℝ} {n i j d l : ℕ}

lemma Plan.close_near (p : Plan n l u) (hj : j ≤ n)
    (hx : w n - x n j ≤ 400 * eta n * w n) (hi : i = j ∨ i = j+1) (d : ℕ) :
    CloseD (w n) u (rate n u) (band n i) (arg n u i d) 1 := by
  have hs (b : ℕ) : Apart (w n) (arg n u i b) := p.off.sep j hj hx i hi b
  have h1 := hs (d+1)
  have h2 := hs (d+1+1)
  rw [arg_pos] at h1
  rw [arg_pos,arg_pos] at h2
  exact ⟨exactR _ _ (w_pos n) (p.big.cut i) (hs d) h1,
    exactR _ _ (w_pos n) (p.big.cut i) h1 h2⟩

lemma Plan.jumpD (p : Plan n l u) (hj : j ≤ n) (hm : Middle n j) (d : ℕ) :
    D (w n) u (rate n u) (band n (j+1)) (arg n u (j+1) (d+1)) ≤
      D (w n) u (rate n u) (band n j) (arg n u j d) := by
  have step := p.big.step hj hm
  have c := step.cut
  have c' := step.cut'
  have ha : arg n u (j+1) (d+1) = arg n u j d + x n j - w n := by rw [arg_pos,arg_rank]
  have hz := x_le n j
  rcases hz.eq_or_lt with eq|lt
  · have hb : band n (j+1) = band n j := by
      unfold band
      rw [Nat.add_sub_cancel,eq,max_eq_left (x_le _ _),max_eq_right (x_le _ _)]
    rw [ha,eq,add_sub_cancel_right,hb]
  by_cases h1 : arg n u (j+1) (d+1) ≤ 0
  · rw [D_zero u _ (w_pos n) c' h1]
    exact (D_bounds p.shape c step.dense step.lo _).1
  by_cases h2 : 2*w n ≤ arg n u j d
  · rw [D_top u _ (w_pos n) c h2]
    exact (D_bounds p.shape c' step.dense step.lo' _).2
  have he : arg n u (j+1) (d+1) ≤ arg n u j d := by linarith
  by_cases hx : w n - x n j ≤ 400 * eta n * w n
  · have g (i : ℕ) (hi : i = j ∨ i = j+1) (a : ℕ) :
        Apart (w n) (arg n u i a) ∧
        Apart (w n) (arg n u i a - w n) ∧
        Apart (w n) (arg n u i a - w n - w n) := by
      rw [←arg_pos,←arg_pos]
      exact ⟨p.off.sep j hj hx i hi _,p.off.sep j hj hx i hi _,p.off.sep j hj hx i hi _⟩
    obtain ⟨a,b,c₁⟩ := g _ (Or.inr rfl) (d+1)
    obtain ⟨d₁,e,f⟩ := g _ (Or.inl rfl) d
    apply exact_rise p.shape c' c a b c₁ d₁ e f (by linarith) (by linarith) he
    · linarith only [ha,hx,w_pos n,mul_le_mul_of_nonneg_right p.big.e_le (w_pos n).le]
    rw [ha,show arg n u j d - (arg n u j d + x n j - w n) = w n - x n j by ring]
    exact (Grid.nat (M n)).sub (Grid.nat _)
  · have h := D_rise p.shape c' c (closeD p.shape c' _) (closeD p.shape c _)
      (by linarith [c'.lo]) (by linarith [c.lo]) (by linarith) he (by linarith)
    have hr := mul_le_mul_of_nonneg_left p.big.w_le p.big.e_pos.le
    linarith only [h,ha,hx,(p.big.band_abs j).2,(p.big.band_abs (j+1)).2,p.big.en,hr]

lemma Plan.before (p : Plan n l u) (hd : d+1 < l) (hj : j ≤ n) :
    F n u (j+1) (d+1) ≤ F n u j d := by
  rcases p.big.rank_cases hj with hm|hf|hb
  · by_cases h0 : 0 < d ∨ w n ≤ arg n u j d
    · rw [p.F_eq (Or.inl (Nat.zero_lt_succ _)),p.F_eq h0]
      exact p.jumpD hj hm d
    push_neg at h0
    obtain ⟨hle,hlt⟩ := h0
    have hd0 : d = 0 := by omega
    subst d
    have ha : S n j + u < w n := by simpa [arg] using hlt
    have hb : arg n u j (0+1) ≤ 0 := by simpa [arg] using sub_nonpos.mpr ha.le
    have hx := p.big.tail hj (Or.inl (by linarith [p.off.lo,w_pos n]))
    have hnew : arg n u (j+1) (0+1) = S n j + u - w n + x n j := by
      rw [arg_rank]; simp [arg]
    rw [p.F_eq (Or.inl (Nat.zero_lt_succ _)),D_low _ _ (p.big.cut (j+1))
      (by linarith [w_pos n] : arg n u (j+1) (0+1) ≤ w n), F,rem_zero,rem_succ,
      R_zero u _ (p.big.cut j) hb,sub_zero]
    rcases le_total (arg n u (j+1) (0+1)) 0 with h|h
    · rw [R_zero u _ (p.big.cut (j+1)) h]
      exact S_nonneg _ _
    · linarith only [hnew,h,hx,R_le p.shape (band n (j+1)) h,p.off.hi,w_pos n]
  · rw [p.F_front hf,p.F_front (rank_front hf),if_neg (Nat.succ_ne_zero _)]
    split
    · exact S_nonneg _ _
    · exact le_rfl
  · rw [p.F_back (rank_back hb) hd,p.F_back hb (by omega : d < l)]

lemma Plan.F_nonneg (p : Plan n l u) (hj : j ≤ n+1) (hd : d < l) :
    0 ≤ F n u j d := by
  induction j with
  | zero => rw [p.F_start]
  | succ j ih =>
    exact (ih (by omega)).trans (sub_nonneg.mp (p.A_nonneg (by omega : j ≤ n) hd))

lemma Plan.next (p : Plan n l u) (hj : j ≤ n) :
    min (K n l u (j+1)) (w n) ≤ F n u j (l-1) := by
  have ht := p.one
  by_cases hk : K n l u (j+1) ≤ 0
  · exact (min_le_left _ _).trans (hk.trans (p.F_nonneg (by omega) (by omega)))
  have hx := p.K_tail hj (lt_of_not_ge hk)
  have hl : 0 < arg n u j l + x n j := by
    by_contra! h
    rw [p.K_eq,arg_rank,R_zero u _ (p.big.cut (j+1)) h] at hk
    exact hk le_rfl
  have ha : arg n u j (l-1) = arg n u j l + w n := by
    have he := arg_pos n u j (l-1)
    rw [show l-1+1=l by omega] at he
    linarith
  by_cases early : arg n u j l < 0 ∧ l = 1
  · apply le_trans (min_le_left _ _)
    have hb := (p.K_step hj).2
    have hz := early.1
    rw [Δ,p.K_eq j,R_zero u _ (p.big.cut j) hz.le,sub_zero] at hb
    rw [early.2,Nat.sub_self,F,rem_zero,rem_succ,
      R_zero u _ (p.big.cut j) (by simpa only [early.2] using hz.le),sub_zero]
    rw [early.2] at hb
    rw [early.2,arg] at hl
    push_cast at hl
    linarith only [hl,hx,hb,p.off.hi,w_pos n]
  have hd : 0 < l-1 ∨ w n ≤ arg n u j (l-1) := by
    by_cases h : l = 1
    · exact Or.inr (by linarith only [ha,(show 0 ≤ arg n u j l from le_of_not_gt fun h' => early ⟨h',h⟩)])
    exact Or.inl (by omega)
  rw [p.F_eq hd,ha]
  have c := p.big.cut j
  by_cases high : w n ≤ arg n u j l
  · rw [D_top u _ (w_pos n) c (by linarith : 2*w n ≤ arg n u j l+w n)]
    exact min_le_right _ _
  apply le_trans (min_le_left _ _)
  have hk' := (p.K_step hj).2
  rw [Δ,p.K_eq j] at hk'
  by_cases low : arg n u j l ≤ 0
  · rw [R_zero u _ c low,sub_zero] at hk'
    rw [D_low _ _ c (by linarith : arg n u j l+w n ≤ w n)]
    have hp : 0 ≤ arg n u j l+w n := by linarith [w_pos n]
    have he := abs_le.mp (closeR p.shape c _ hp (by linarith))
    linarith only [he.1,(p.shape.lines hp).1,hk',hx,hl,c.hi,p.big.w_large]
  rw [D_high _ _ (w_pos n) c (by linarith : w n ≤ arg n u j l+w n),add_sub_cancel_right]
  have he := abs_le.mp (closeR p.shape c (arg n u j l) (by linarith) (by linarith))
  have h1 := (p.shape.lines (by linarith : 0 ≤ w n-arg n u j l)).1
  have h2 := (p.shape.lines (by linarith : 0 ≤ arg n u j l)).2
  linarith only [h1,h2,p.shape.bal,hk',he.2,hx,c.hi,p.big.w_large]

end Furedi.U
