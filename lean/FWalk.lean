import FDistance

/-! The transition kernel and powers of the averaging operator. -/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi
set_option maxHeartbeats 1250000

variable {n r t : ℕ} {x y z : Cube n}

def kernel (r : ℕ) (x y : Cube n) : ℝ :=
  if y ∈ near r x then 1/deg r x else 0

def walk (r : ℕ) : ℕ → Cube n → Cube n → ℝ
  | 0, x, z => if x=z then 1 else 0
  | t+1, x, z => ∑ y, kernel r x y * walk r t y z

def smooth (r t : ℕ) (f : Cube n → ℝ) (x : Cube n) := ∑ y, walk r t x y * f y

theorem kernel_nn (r : ℕ) (x y : Cube n) : 0 ≤ kernel r x y := by
  have := deg_nn r x
  unfold kernel; split <;> positivity

theorem walk_nn (r t : ℕ) (x z : Cube n) : 0 ≤ walk r t x z := by
  induction t generalizing x with
  | zero => simp only [walk];split <;> norm_num
  | succ t ih => rw [walk]; exact sum_nonneg fun y _ => mul_nonneg (kernel_nn _ _ _) (ih _)

theorem kernel_sum (x : Cube n) (f : Cube n → ℝ) (r : ℕ) :
    (∑ y, kernel r x y * f y) = (∑ y ∈ near r x, f y) / deg r x := by
  simp only [kernel,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← mul_sum,one_div_mul_eq_div,sum_div]

theorem kernel_total (hr : r < n) (hx : x ∈ nodes n r) :
    ∑ y, kernel r x y = 1 := by
  have eq := kernel_sum x (fun _ => 1) r
  simp only [mul_one,sum_const,nsmul_eq_mul] at eq
  exact eq.trans (div_self (deg_pos hr hx).ne')

theorem walk_total (t) (hr : r < n) (hx : x ∈ nodes n r) :
    ∑ y, walk r t x y = 1 := by
  induction t generalizing x with
  | zero => simp [walk]
  | succ t ih =>
    simp only [walk]
    rw [sum_comm,← kernel_total hr hx]
    apply sum_congr rfl
    intro y _
    rw [← mul_sum]
    by_cases h : y ∈ near r x
    · rw [ih (near_target h),mul_one]
    simp [kernel,h]

theorem walk_step (r t : ℕ) (x z : Cube n) :
    walk r (t+1) x z = ∑ y, walk r t x y * kernel r y z := by
  induction t generalizing x with
  | zero => simp [walk,mul_ite,ite_mul]
  | succ t ih =>
    rw [walk]
    simp only [ih,mul_sum]
    rw [sum_comm]
    simp only [walk,sum_mul,mul_assoc]

@[simp] theorem walk_one (r) (x z : Cube n) : walk r 1 x z = kernel r x z := by
  rw [walk_step]
  simp [walk,ite_mul]

theorem walk_link (e : walk r (t+1) x z ≠ 0) :
    ∃ y ∈ near r x, walk r t y z ≠ 0 := by
  rw [walk] at e
  obtain ⟨y,_,ne⟩ := exists_ne_zero_of_sum_ne_zero e
  have h : y ∈ near r x := by
    by_contra no
    simp [kernel,no] at ne
  exact ⟨y,h,right_ne_zero_of_mul ne⟩

theorem walk_dist (e : walk r t x z ≠ 0) : gap x z ≤ t := by
  induction t generalizing x with
  | zero =>
    by_cases h : x = z
    · simp [h]
    simp [walk,h] at e
  | succ t ih =>
    obtain ⟨y,a,b⟩ := walk_link e
    have := ih b
    rcases gap_next a z with l|l <;> omega

theorem walk_local (e : walk r t x z ≠ 0) : z ∈ ball x t :=
  in_ball.mpr (walk_dist e)

theorem walk_target (hx : x ∈ nodes n r) (e : walk r t x z ≠ 0) :
    z ∈ nodes n r := by
  induction t generalizing x with
  | zero =>
    by_cases h : x = z
    · exact h ▸ hx
    simp [walk,h] at e
  | succ t ih =>
    obtain ⟨y,a,b⟩ := walk_link e
    exact ih (near_target a) b

theorem walk_parity (hx : x ∈ nodes n r) (e : walk r t x z ≠ 0) :
    (z.card + t) % 2 = x.card % 2 := by
  induction t generalizing x with
  | zero =>
    by_cases h : x = z
    · simp [h]
    simp [walk,h] at e
  | succ t ih =>
    obtain ⟨y,a,b⟩ := walk_link e
    have := ih (near_target a) b
    rcases near_pair a with p|p <;> omega

@[simp] theorem smooth_zero (r) (f : Cube n → ℝ) (x) : smooth r 0 f x = f x := by
  simp [smooth,walk,ite_mul]

theorem smooth_succ (r t) (f : Cube n → ℝ) (x) :
    smooth r (t+1) f x = (∑ y ∈ near r x, smooth r t f y)/deg r x := by
  rw [← kernel_sum]
  unfold smooth
  simp only [walk,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem smooth_weight (hr : r < n) (hx : x ∈ nodes n r) (t) (f : Cube n → ℝ) :
    deg r x * smooth r (t+1) f x = ∑ y ∈ near r x, smooth r t f y := by
  rw [smooth_succ,mul_div_cancel₀ _ (deg_pos hr hx).ne']

end Furedi
