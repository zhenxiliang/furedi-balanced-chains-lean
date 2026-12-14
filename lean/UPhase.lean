import URanks

/-! A single integral shift keeps the absorption steps away from
near-maximal ranks. -/
open Finset
noncomputable section
namespace Furedi.U
variable [Target]

variable {n i j : ℕ}

def loss (n i : ℕ) := (i:ℝ)*w n - S n i

lemma loss_add (n i : ℕ) : loss n (i+1) = loss n i + (w n - x n i) := by
  unfold loss
  rw [S_add]
  push_cast
  ring

lemma loss_mono (n : ℕ) : Monotone (loss n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [loss_add]
  linarith [x_le n i]

lemma loss_bound {c : ℕ} (hc : c ≤ n/2) (hi : c ≤ i) (hi' : i ≤ n-c+1) :
    loss n i - loss n c ≤ ((i:ℝ)-c) * (w n - x n c) := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have h1 : i ≤ n := by omega
    have h2 : c ≤ min i (n-i) := by omega
    have hx := x_mono h2 (fold h1).1
    rw [(fold h1).2] at hx
    rw [loss_add]
    push_cast
    linarith only [hx, ih (by omega)]

lemma Big.near_t (hn : Big n) (hj : j ≤ n)
    (hx : w n - x n j ≤ 400 * eta n * w n) :
    ((↑(n/2:ℕ):ℝ)-↑(min j (n-j))) * eta n ≤ 1 / 35000 := by
  let t : ℝ := (↑(n/2:ℕ):ℝ)-↑(min j (n-j))
  have hw := w_pos n
  have hl : w n / 2 ≤ x n j := by
    linarith only [hx, hw, mul_le_mul_of_nonneg_right hn.e_le hw.le]
  have h1 : t^2 ≤ 800 * (n:ℝ) * eta n := by
    apply le_of_mul_le_mul_right _ hw
    have hg : t^2*x n j ≤ n*(w n-x n j) := mid_gap hj
    linarith only [hg, mul_le_mul_of_nonneg_left (show w n ≤ 2 * x n j by linarith) (sq_nonneg t),
      mul_le_mul_of_nonneg_left hx hn.pos.le, mul_nonneg hn.pos.le (x_nonneg n j)]
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
  change (t*eta n)^2 ≤ _
  rw [div_pow, le_div_iff₀ (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (eta n)), hn.cubic]

lemma Big.near_loss (hn : Big n) (hj : j ≤ n)
    (hx : w n - x n j ≤ 400 * eta n * w n)
    (hi : i = j ∨ i = j+1) :
    |loss n i - loss n (n/2)| ≤ w n / 32 := by
  let c := min j (n-j)
  let b := n-c+1
  have hc : c ≤ n/2 := (fold hj).1
  have h1 : c ≤ i := by dsimp [c]; omega
  have h2 : i ≤ b := by dsimp [b, c]; omega
  have h3 : n/2 ≤ b := by dsimp [b]; omega
  have h4 : (b:ℝ) ≤ 2*(↑(n/2:ℕ):ℝ) - c + 2 := by
    have hh : (b:ℝ)+c ≤ 2*(↑(n/2:ℕ):ℝ)+2 := by
      exact_mod_cast (by dsimp [b]; omega : b+c ≤ 2*(n/2)+2)
    linarith only [hh]
  have h5 : (c:ℝ) ≤ b := by exact_mod_cast (by omega : c ≤ b)
  have ht : ((↑(n/2:ℕ):ℝ)-c)*eta n ≤ 1/35000 := hn.near_t hj hx
  have hb : ((b:ℝ)-c)*eta n ≤ 1/16000 := by
    linarith only [mul_le_mul_of_nonneg_right h4 hn.e_pos.le, ht, hn.e_le]
  have h6 : loss n b - loss n c ≤ w n / 32 := by
    have hl := loss_bound hc (show c ≤ b by omega) (show b ≤ n-c+1 from le_rfl)
    rw [show x n c = x n j from (fold hj).2] at hl
    linarith only [hl, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h5),
      mul_le_mul_of_nonneg_right hb (w_pos n).le, w_pos n]
  exact abs_le.mpr ⟨by linarith only [h6, loss_mono n h1, loss_mono n h3],
    by linarith only [h6, loss_mono n h2, loss_mono n hc]⟩

def Apart (v y : ℝ) := y ≤ -v/16 ∨ v/16 ≤ y

structure Offset (n : ℕ) (u : ℝ) : Prop where
  integral : ∃ r : ℕ, u = r
  lo : w n / 8 ≤ u
  hi : u ≤ 7 * w n / 8
  sep : ∀ j, j ≤ n → w n - x n j ≤ 400 * eta n * w n →
    ∀ i, (i = j ∨ i = j+1) → ∀ d : ℕ, Apart (w n) (S n i + u - d*w n)

omit [Target] in
lemma integral_offset (v s : ℕ) (hv : 8 ≤ v) :
    ∃ u z : ℕ, v ≤ 8*u ∧ 8*u ≤ 7*v ∧
      8*(z*v) + v ≤ 8*(s+u) ∧ 8*(s+u) + v ≤ 8*((z+1)*v) := by
  have hr := Nat.mod_lt s (by omega : 0 < v)
  have he := Nat.div_add_mod s v
  rw [Nat.mul_comm v] at he
  by_cases h : 2*(s%v) ≤ v
  · refine ⟨v/4, s/v, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · refine ⟨3*v/4, s/v+1, ?_⟩
    simp only [Nat.add_mul, Nat.one_mul]
    omega

lemma Big.offset (hn : Big n) : ∃ u, Offset n u := by
  let s := ∑ i ∈ range (n/2), n.choose i
  have hs : S n (n/2) = s := by simp [s,S,x]
  have hw : 8 ≤ M n := by
    have hv : (8:ℝ) ≤ M n := by change _ ≤ w n; linarith [hn.w_large]
    exact_mod_cast hv
  obtain ⟨r,z,h1,h2,h3,h4⟩ := integral_offset (M n) s hw
  have hu : w n ≤ 8*(r:ℝ) := by unfold w; exact_mod_cast h1
  have hu' : 8*(r:ℝ) ≤ 7*w n := by unfold w; exact_mod_cast h2
  have hm : 8*((z:ℝ)*w n) + w n ≤ 8*(S n (n/2)+r) := by
    rw [hs]; unfold w; exact_mod_cast h3
  have hm' : 8*(S n (n/2)+r) + w n ≤ 8*(((z:ℝ)+1)*w n) := by
    rw [hs]; unfold w; exact_mod_cast h4
  refine ⟨r, ⟨r,rfl⟩, by linarith, by linarith, ?_⟩
  intro j hj hx i hi d
  obtain ⟨hl,hr⟩ := abs_le.mp (hn.near_loss hj hx hi)
  unfold loss at hl hr
  by_cases h : z+i < d+n/2
  · have hh : (z:ℝ)+i+1 ≤ (d:ℝ)+↑(n/2:ℕ) := by exact_mod_cast h
    left
    linarith only [hm', hl, mul_le_mul_of_nonneg_right hh (w_pos n).le, w_pos n]
  · have hh : (d:ℝ)+↑(n/2:ℕ) ≤ (z:ℝ)+i := by exact_mod_cast le_of_not_gt h
    right
    linarith only [hm, hr, mul_le_mul_of_nonneg_right hh (w_pos n).le, w_pos n]

end Furedi.U
