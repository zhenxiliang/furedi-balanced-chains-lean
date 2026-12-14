import UPlan

/-! First differences on ranks, including the unsplit remainder. -/
open Finset
noncomputable section
namespace Furedi.U
variable [Target]

variable {u : ℝ} {n i j d l : ℕ}

lemma Big.rank_cases (hn : Big n) (hj : j ≤ n) :
    Middle n j ∨ S n (j+1) ≤ w n/1000 ∨ S n (n+1) - S n j ≤ w n/1000 := by
  by_cases hm : Middle n j
  · exact Or.inl hm
  right
  unfold Middle at hm
  by_cases h : 3*j < n
  · exact Or.inl (hn.left h)
  · exact Or.inr (hn.right hj (by omega))

lemma rank_front (hi : S n (j+1) ≤ w n/1000) : S n j ≤ w n/1000 :=
  (S_mono n (Nat.le_succ j)).trans hi

lemma rank_back (hi : S n (n+1) - S n j ≤ w n/1000) :
    S n (n+1) - S n (j+1) ≤ w n/1000 := by
  linarith only [hi,S_mono n (Nat.le_succ j)]

lemma Plan.A_front (p : Plan n l u) (hi : S n (j+1) ≤ w n/1000) (d : ℕ) :
    A n u j d = if d = 0 then x n j else 0 := by
  rw [A, p.F_front hi, p.F_front (rank_front hi), S_add]
  split <;> ring

lemma Plan.A_back (p : Plan n l u) (hi : S n (n+1) - S n j ≤ w n/1000) (hd : d < l) :
    A n u j d = 0 := by
  rw [A, p.F_back (rank_back hi) hd, p.F_back hi hd, sub_self]

lemma Plan.ΔK_front (p : Plan n l u) (hi : S n (j+1) ≤ w n/1000) :
    Δ (K n l u) j = 0 := by
  rw [Δ,p.K_front hi,p.K_front (rank_front hi), sub_self]

lemma Plan.ΔK_back (p : Plan n l u) (hi : S n (n+1) - S n j ≤ w n/1000) :
    Δ (K n l u) j = x n j := by
  rw [Δ,p.K_back (rank_back hi),p.K_back hi,S_add]
  ring

omit [Target] in
lemma Big.self_chunk (hn : Big n) (j : ℕ) : Chunk (eta n*x n j) (x n j) := by
  right
  exact mul_le_of_le_one_left (x_nonneg n j) (by linarith [hn.e_le])

lemma Plan.A_chunk (p : Plan n l u) (hj : j ≤ n) (hd : d < l) :
    Chunk (eta n*x n j) (A n u j d) := by
  rcases p.big.rank_cases hj with hm|hf|hb
  · have step := p.big.step hj hm
    by_cases he : d = 0
    · rw [he,A,F,F,rem_zero,rem_zero,rem_succ,rem_succ,arg_rank,S_add]
      convert T_increment p.shape step (arg n u j (0+1)) using 1
      ring
    · rw [A,p.F_eq (Or.inl (by omega : 0 < d)),p.F_eq (Or.inl (by omega : 0 < d)),arg_rank]
      exact D_increment p.shape step _
  · rw [p.A_front hf]
    split
    · exact p.big.self_chunk _
    · exact Or.inl rfl
  · rw [p.A_back hb hd]
    exact Or.inl rfl

lemma Plan.A_nonneg (p : Plan n l u) (hj : j ≤ n) (hd : d < l) :
    0 ≤ A n u j d :=
  (p.A_chunk hj hd).nn (mul_nonneg p.big.e_pos.le (x_nonneg n j))

lemma Plan.K_step (p : Plan n l u) (hj : j ≤ n) :
    Chunk (eta n*x n j) (Δ (K n l u) j) ∧ Δ (K n l u) j ≤ x n j := by
  rcases p.big.rank_cases hj with hm|hf|hb
  · have step := p.big.step hj hm
    rw [Δ,p.K_eq,p.K_eq,arg_rank]
    refine ⟨R_increment p.shape step _,?_⟩
    exact sub_nonneg.mp ((T_increment p.shape step (arg n u j l)).nn (by linarith [step.dense]))
  · rw [p.ΔK_front hf]
    exact ⟨Or.inl rfl,x_nonneg n j⟩
  · rw [p.ΔK_back hb]
    exact ⟨p.big.self_chunk _,le_rfl⟩

lemma Plan.K_mono (p : Plan n l u) (hij : i ≤ j) (hj : j ≤ n+1) :
    K n l u i ≤ K n l u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have ha := (p.K_step (show j ≤ n by omega)).1
    exact (ih (by omega)).trans
      (sub_nonneg.mp (ha.nn (mul_nonneg p.big.e_pos.le (x_nonneg n j))))

lemma Plan.K_large (p : Plan n l u) (hj : j ≤ n) (hm : Middle n j) (hk : 0 < K n l u j) :
    x n j / 10 ≤ Δ (K n l u) j := by
  rw [p.K_eq] at hk
  have ha : 0 ≤ arg n u j l := by
    by_contra! bad
    rw [R_zero u _ (p.big.cut j) bad.le] at hk
    exact lt_irrefl _ hk
  rw [Δ,p.K_eq,p.K_eq,arg_rank]
  exact R_increment_large p.shape (p.big.step hj hm) ha

lemma Plan.K_tail (p : Plan n l u) (hj : j ≤ n) (hk : 0 < K n l u (j+1)) :
    x n j ≤ w n/10^6 := by
  rw [p.K_eq] at hk
  have ha : 0 < arg n u (j+1) l := by
    by_contra! bad
    rw [R_zero u _ (p.big.cut (j+1)) bad] at hk
    exact lt_irrefl _ hk
  apply p.big.tail hj
  right
  unfold arg at ha
  linarith only [ha,p.upper,p.off.hi,w_pos n]

lemma Plan.K_sum (_p : Plan n l u) (j : ℕ) :
    (∑ d ∈ range l, A n u j d) + Δ (K n l u) j = x n j := by
  have hF (i : ℕ) : (∑ d ∈ range l, F n u i d) = S n i - K n l u i := by
    unfold F K
    rw [sum_range_sub',rem_zero]
  unfold A
  rw [sum_sub_distrib,hF,hF,Δ,S_add]
  ring

end Furedi.U
