import UTail

/-! Pass from grid-valued cumulative masses to the natural-number
quantities in the public diagram. -/
open Finset
noncomputable section
namespace Furedi.U.Window
variable [Target]

variable {u : ℝ} {n i j d l : ℕ}
variable (q : Window n l u)

def bins (j d : ℕ) :=
  if d < l then ⌊A n u j d⌋₊ else if d = l then ⌊Δ q.P j⌋₊ else ⌊Δ q.Q j⌋₊

def g (j : ℕ) := ⌊Δ q.G j⌋₊

lemma cast_A (hj : j ≤ n) (hd : d < l) : (q.bins j d:ℝ) = A n u j d := by
  rw [bins,if_pos hd]
  exact ((q.plan.F_grid (j+1) d).sub (q.plan.F_grid j d)).floor (q.plan.A_nonneg hj hd)

lemma cast_P (hj : j ≤ n) : (q.bins j l:ℝ) = Δ q.P j := by
  rw [bins,if_neg (lt_irrefl l), if_pos rfl]
  exact ((q.P_grid (j+1)).sub (q.P_grid j)).floor (q.Δnn hj).1

lemma cast_Q (hj : j ≤ n) : (q.bins j (l+1):ℝ) = Δ q.Q j := by
  rw [bins,if_neg (by omega : ¬ l+1 < l),if_neg (by omega : l+1 ≠ l)]
  exact ((q.Q_grid (j+1)).sub (q.Q_grid j)).floor (q.Δnn hj).2

lemma cast_g (hj : j ≤ n) : (q.g j:ℝ) = Δ q.G j :=
  ((q.G_grid (j+1)).sub (q.G_grid j)).floor (q.G_diff hj).1

lemma part (hj : j ≤ n) : q.g j ≤ q.bins j (l+1) := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [q.cast_g hj,q.cast_Q hj]
  exact (q.G_diff hj).2

lemma row (hj : j ≤ n) : ∑ d ∈ range (l+1+1), q.bins j d = n.choose j := by
  apply (Nat.cast_injective (R:=ℝ))
  rw [sum_range_succ,sum_range_succ,Nat.cast_add,Nat.cast_add,q.cast_Q hj,q.cast_P hj,
    Nat.cast_sum, sum_congr (s₁:=range l) (s₂:=range l) (g:=A n u j) rfl
      (fun d hd => q.cast_A hj (mem_range.mp hd)),add_assoc,q.Δsum]
  exact q.plan.K_sum j

lemma dense (hj : j ≤ n) (hd : d ≤ l+1) (hp : 0 < q.bins j d) :
    eta n * n.choose j ≤ (q.bins j d:ℝ) := by
  have h : Chunk (eta n*x n j) (q.bins j d:ℝ) := by
    rcases lt_trichotomy d l with ht|eq|ht
    · rw [q.cast_A hj ht]
      exact q.plan.A_chunk hj ht
    · rw [eq,q.cast_P hj]
      exact (q.chunks hj).1
    · rw [show d=l+1 by omega,q.cast_Q hj]
      exact (q.chunks hj).2
  exact h.positive (Nat.cast_pos.mpr hp)

lemma outside (hj : j ≤ n) (ho : 3*j < n ∨ 2*n < 3*j) (hd : d ≤ l+1)
    (hp : 0 < q.bins j d) : q.bins j d = n.choose j := by
  have hp' : 0 < (q.bins j d:ℝ) := Nat.cast_pos.mpr hp
  apply Nat.cast_injective (R:=ℝ)
  change (q.bins j d:ℝ) = x n j
  rcases ho with hl|hr
  · have hf := q.plan.big.left hl
    have hz := q.Δsum j
    rw [q.plan.ΔK_front hf] at hz
    obtain ⟨h1,h2⟩ := q.Δnn hj
    rcases lt_trichotomy d l with ht|eq|ht
    · rw [q.cast_A hj ht,q.plan.A_front hf] at hp' ⊢
      split at hp' <;> simp_all only [if_true,if_false,lt_self_iff_false]
    · rw [eq,q.cast_P hj] at hp'
      linarith only [hp',hz,h2]
    · rw [show d=l+1 by omega,q.cast_Q hj] at hp'
      linarith only [hp',hz,h1]
  · have hb := q.plan.big.right hj hr
    have hbj : q.b ≤ j := by
      by_contra! h
      have h1 := q.plan.K_mono h.le q.top
      have h2 := q.finish.1
      rw [q.plan.K_back hb] at h1
      rw [q.plan.K_back (by linarith [w_pos n] : S n (n+1) - S n (n+1) ≤ w n/1000)] at h2
      linarith only [h1,h2,hb,w_pos n]
    rcases lt_trichotomy d l with ht|eq|ht
    · rw [q.cast_A hj ht,q.plan.A_back hb ht] at hp'
      exact (lt_irrefl _ hp').elim
    · rw [eq,q.cast_P hj,(q.late hbj).1] at hp'
      exact (lt_irrefl _ hp').elim
    · rw [show d=l+1 by omega,q.cast_Q hj,(q.late hbj).2,q.plan.ΔK_back hb]

lemma sum_A (hi : i ≤ n+1) (hd : d < l) :
    (↑(∑ j ∈ range i, q.bins j d):ℝ) = F n u i d := by
  rw [Nat.cast_sum]
  calc
    _ = ∑ j ∈ range i, (F n u (j+1) d - F n u j d) :=
      sum_congr rfl fun j hj => q.cast_A (by have := mem_range.mp hj; omega) hd
    _ = _ := by rw [sum_range_sub (fun j => F n u j d),q.plan.F_start,sub_zero]

lemma sum_P (hi : i ≤ n+1) :
    (↑(∑ j ∈ range i, q.bins j l):ℝ) = q.P i := by
  rw [Nat.cast_sum]
  calc
    _ = ∑ j ∈ range i, (q.P (j+1) - q.P j) :=
      sum_congr rfl fun j hj => q.cast_P (by have := mem_range.mp hj; omega)
    _ = _ := by rw [sum_range_sub,q.P_start,sub_zero]

lemma sum_PG (hi : i ≤ n+1) :
    (↑(∑ j ∈ range i, (q.bins j l + q.g j)):ℝ) = q.P i + q.G i := by
  rw [sum_add_distrib,Nat.cast_add,q.sum_P hi,Nat.cast_sum]
  congr 1
  calc
    _ = ∑ j ∈ range i, (q.G (j+1) - q.G j) :=
      sum_congr rfl fun j hj => q.cast_g (by have := mem_range.mp hj; omega)
    _ = _ := by rw [sum_range_sub,q.G_start,sub_zero]

lemma sum_H (hi : i ≤ n+1) :
    (↑(∑ j ∈ range i, (q.bins j (l+1) - q.g j)):ℝ) = q.H i := by
  rw [Nat.cast_sum]
  calc
    _ = ∑ j ∈ range i, (q.H (j+1)-q.H j) := by
      refine sum_congr rfl ?_
      intro j hj
      have h : j ≤ n := by have := mem_range.mp hj; omega
      rw [Nat.cast_sub (q.part h),q.cast_Q h,q.cast_g h]
      unfold H Δ
      ring
    _ = _ := by rw [sum_range_sub,show q.H 0 = 0 by rw [H,q.Q_start,q.G_start,sub_zero],sub_zero]

lemma diagram : Diagram n (l+1) q.bins q.g where
  row _ hj := q.row hj
  dense _ hj _ hd hp := q.dense hj hd hp
  outside _ hj ho _ hd hp := q.outside hj ho hd hp
  full d hd := by
    apply Nat.cast_injective (R:=ℝ)
    rw [q.sum_A le_rfl (by omega : d < l),q.plan.F_end (by omega : d < l)]
    rfl
  before d hd j hj := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [q.sum_A (by omega : j+1 ≤ n+1) (by omega : d+1 < l),
      q.sum_A (by omega : j ≤ n+1) (by omega : d < l)]
    exact q.plan.before (by omega) hj
  part _ hj := q.part hj
  total := by
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.add_sub_cancel,q.sum_PG le_rfl,q.P_end,q.G_end]
    change q.Z + (w n - q.Z) = w n
    ring
  next j hj := by
    apply (Nat.cast_le (α:=ℝ)).mp
    have := q.plan.one
    rw [Nat.add_sub_cancel,show l+1-2=l-1 by omega,q.sum_PG (by omega),
      q.sum_A (by omega : j ≤ n+1) (by omega : l-1 < l)]
    exact q.next hj
  last j hj := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.add_sub_cancel,q.sum_H (by omega),q.sum_P (by omega)]
    exact q.last hj

end Furedi.U.Window

namespace Furedi
variable [Target]
open U

theorem schedule {n : ℕ} (hn : 2^320 ≤ n) (mass : 2*M n ≤ 2^n) : Scheduled n := by
  obtain ⟨l,u,p⟩ := Big.plan (n:=n) hn mass
  obtain ⟨q⟩ := p.window
  refine ⟨l+1, by have := p.one; omega, ?_, ?_, q.bins, q.g, q.diagram⟩
  · have h := p.lower
    rw [S_total,w] at h
    exact_mod_cast h
  · have h := p.upper
    rw [S_total,w] at h
    rw [show l+1+1=l+2 by omega]
    exact_mod_cast h

end Furedi
