import FEst
import FSpace
import RndTail

/-! Local probabilistic inputs. First sample the whole opposite parity
class conditionally. The remaining test is a sum of independent linear
forms; its quadratic budget is a short random walk estimate. -/
open BooleanExtensions Finset TestRounding
open scoped Classical
noncomputable section
namespace Furedi
set_option maxHeartbeats 1750000
variable {n r t : ℕ} {x y z : Cube n}

def factor (r : ℕ) (b : Cube n → ℝ) (x : Cube n) :=
  if x.card = r then -b x else b x

def error (r : ℕ) (b : Cube n → ℝ) (x : Cube n) : ℝ :=
  factor r b x * (smooth r 1 b x - 1)

def Good (r : ℕ) (b : Cube n → ℝ) (x : Cube n) : Prop :=
  |smooth r 1 b x - 1| ≤ tiny ∧
    ∀ t, 1 ≤ t → t ≤ 3 → |smooth r t (error r b) x| ≤ tol n t

def capBound (b : Cube n → ℝ) := ∀ x, 0 ≤ b x ∧ b x ≤ invEta n

theorem smooth_congr {b c : Cube n → ℝ} (a : ∀ y ∈ ball x t, b y = c y) :
    smooth r t b x = smooth r t c x := by
  apply sum_congr rfl
  intro y _
  by_cases e : walk r t x y = 0
  · rw [e,zero_mul,zero_mul]
  rw [a _ (walk_local e)]

theorem good_congr {b c : Cube n → ℝ} (a : ∀ y ∈ ball x 7, b y = c y) :
    Good r b x ↔ Good r c x := by
  have head : smooth r 1 b x = smooth r 1 c x :=
    smooth_congr (fun y h => a _ (ball_mono (by decide : 1 ≤ 7) h))
  have series (t : ℕ) (ht : t ≤ 3) :
      smooth r t (error r b) x = smooth r t (error r c) x := by
    apply smooth_congr
    intro y hy
    have e : smooth r 1 b y = smooth r 1 c y := smooth_congr
      (fun _ h => a _ (ball_mono (by omega : t+1 ≤ 7) (ball_trans hy h)))
    simp only [error,factor,a y (ball_mono (by omega : t ≤ 7) hy),e]
  unfold Good
  rw [head]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  exact forall_congr' fun _ => forall_congr' fun ht => by rw [series t ht]

def weights (r t : ℕ) (b : Cube n → ℝ) (x z : Cube n) : ℝ :=
  ∑ y, walk r t x y * factor r b y * kernel r y z

theorem factor_abs {b : Cube n → ℝ} (hb : capBound b) (r) (y) :
    |factor r b y| ≤ invEta n := by
  unfold factor;split <;> simp [abs_of_nonneg (hb y).1,(hb y).2]

theorem weights_bound {b : Cube n → ℝ} (hb : capBound b) (x z) (r t) :
    |weights r t b x z| ≤ walk r (t+1) x z * invEta n := by
  rw [walk_step,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  rw [abs_mul,abs_mul,abs_of_nonneg (kernel_nn _ _ _),abs_of_nonneg (walk_nn _ _ _ _),
    mul_right_comm _ _ (invEta n)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (factor_abs hb _ _) (walk_nn _ _ _ _)) (kernel_nn _ _ _)

theorem noise_linear {b c d : Cube n → ℝ} (hr : r < n) (hx : x ∈ nodes n r)
    (left : ∀ y, (y.card+t)%2=x.card%2 → d y=b y)
    (right : ∀ z, (z.card+(t+1))%2=x.card%2 → d z=c z) :
    smooth r t (error r d) x = ∑ z, weights r t b x z * (c z-1) := by
  unfold weights
  simp only [sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun z y =>
    walk r t x y * factor r b y * kernel r y z * (c z - 1))]
  apply sum_congr rfl
  intro y _
  by_cases e : walk r t x y = 0
  · simp [e]
  have hy := walk_target hx e
  have l := walk_parity hx e
  have q : smooth r 1 d y - 1 = ∑ z, kernel r y z * (c z - 1) := by
    simp only [smooth,walk_one,mul_sub,mul_one,sum_sub_distrib,kernel_total hr hy]
    apply congrArg (· - 1)
    apply sum_congr rfl
    intro z _
    by_cases g : z ∈ near r y
    · have par : (z.card+(t+1))%2=x.card%2 := by
        rcases near_pair g with a|a <;> omega
      rw [right _ par]
    simp [kernel,g]
  rw [error,q,←mul_assoc,mul_sum]
  simp only [factor,left _ l,mul_assoc]

section Laws
variable {X : Type} [Fintype X]
def sample (b : Cube n → X → ℝ) (z : Cube n → X) (v : Cube n) := b v (z v)

theorem first_prob (hn : U.Big n) (hr : Central n r) (hx : x ∈ nodes n r)
    (μ : Cube n → Law X) (b : Cube n → X → ℝ) (hb : ∀ i, (μ i).avg (b i) = 1)
    (lohi : ∀ i a, 0 ≤ b i a ∧ b i a ≤ invEta n) :
    (joint μ).prob (fun z => tiny < |smooth r 1 (sample b z) x - 1|) ≤ 1/(n:ℝ)^200 := by
  have vn := inv_pos hn
  have np := hn.pos
  have f := Rnd.conditional_linear (n:=n) (by have := hn.nat;omega) μ univ
    (fun z => smooth r 1 (sample b z) x - 1)
    (fun _ i => walk r 1 x i) b (fun i => invEta n * walk r 1 x i)
  apply f _ hb _ (U:=invEta n^2*(4/(n:ℝ))) (by positivity) _ tiny_pos (arithmetic hn)
  · intro a c
    simp only [smooth,sample,mem_univ,if_true,mul_sub,sum_sub_distrib,mul_one,
      walk_total _ hr.lt hx]
  · intro _ i a
    rw [abs_mul,abs_of_nonneg (walk_nn _ _ _ _),mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_bound hn _ (lohi i a).1 (lohi i a).2)
      (walk_nn _ _ _ _)
  · simp only [mul_pow,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [walk_one]
    have kpos := deg_pos hr.lt hx
    calc
      _ ≤ ∑ i, kernel r x i * (4/(n:ℝ)) := by
        apply sum_le_sum
        intro i _
        rw [sq]
        apply mul_le_mul_of_nonneg_left _ (kernel_nn _ _ _)
        unfold kernel
        split
        · rw [div_le_div_iff₀ kpos np,one_mul]
          exact hr.deg hx
        positivity
      _ = _ := by rw [←sum_mul,kernel_total hr.lt hx,one_mul]

theorem drift_prob (hn : U.Big n) (hr : Central n r) (hx : x ∈ nodes n r)
    (μ : Cube n → Law X) (b : Cube n → X → ℝ) (hb : ∀ i, (μ i).avg (b i) = 1)
    (lohi : ∀ i a, 0 ≤ b i a ∧ b i a ≤ invEta n) (ti : 1 ≤ t) (tu : t ≤ 3) :
    (joint μ).prob (fun z => tol n t < |smooth r t (error r (sample b z)) x|) ≤ 1/(n:ℝ)^200 := by
  have vn := inv_pos hn
  have np := hn.pos
  let A := univ.filter fun i : Cube n => (i.card+(t+1))%2 = x.card%2
  refine Rnd.conditional_linear (n:=n) (by have := hn.nat;omega) μ A _
    (fun z i => weights r t (sample b z) x i) b (fun i => walk r (t+1) x i * invEta n^2)
    ?_ hb ?_ (by positivity) ?_ (tol_pos hn t) (error_est hn ti tu)
  · intro a c
    apply noise_linear hr.lt hx (c:=sample b c)
    · intro i h
      have ne : i ∉ A := by simp only [A,mem_filter,mem_univ,true_and];omega
      simp [sample,ne]
    · intro i h
      have e : i ∈ A := mem_filter.mpr ⟨mem_univ _,h⟩
      simp [sample,e]
  · intro a i c
    dsimp only
    rw [abs_mul, pow_two,← mul_assoc]
    exact mul_le_mul (weights_bound (b:=sample b a) (fun v => lohi v _) _ _ _ _)
      (norm_bound hn _ (lohi i c).1 (lohi i c).2) (abs_nonneg _)
      (mul_nonneg (walk_nn _ _ _ _) vn.le)
  · simp only [mul_pow,← sum_mul,← pow_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (l2_bound hr hx (by omega : t+1 ≤ 4)) (by positivity)
end Laws
end Furedi
