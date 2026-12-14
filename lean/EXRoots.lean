import EXWidth

/-!
# Uniform comparison of reciprocal binomial square roots

All numerical estimates at a fixed lower endpoint reduce to rational
inequalities by squaring. The comparison also allows an extra power of
the ambient dimension and a second binomial coefficient in the numerator.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d a l : ℕ} {C : ℝ}

lemma choose_scaled_ratio (hd : d ≤ n) (ha : l+a ≤ k) (hk : k ≤ d) :
    n^a * n.choose l * d.choose k ≤ d^a * d.choose l * n.choose k := by
  have hkl : l ≤ k := by omega
  induction k, hkl using Nat.le_induction generalizing a with
  | base =>
    rw [show a=0 by omega,pow_zero,pow_zero,one_mul,one_mul,mul_comm]
  | succ k hkl ih =>
    have h := ih (a:=a-1) (by omega) (by omega)
    have e : n^(a-(a-1)) * (d-k) ≤ d^(a-(a-1)) * (n-k) := by
      cases a with
      | zero => simpa using Nat.sub_le_sub_right hd k
      | succ a =>
        rw [show a+1-(a+1-1) = 1 by omega,pow_one,pow_one,
          Nat.mul_sub,Nat.mul_sub,Nat.mul_comm n d]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hd) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_assoc (n^a * _),mul_assoc (d^a * _),Nat.choose_succ_right_eq,
      Nat.choose_succ_right_eq]
    have f (s : ℕ) : s^(a-1)*s^(a-(a-1)) = s^a := by
      rw [← pow_add,show a-1+(a-(a-1)) = a by omega]
    calc
      _ = (n^(a-1) * n.choose l * d.choose k) * (n^(a-(a-1)) * (d-k)) := by
        rw [← f n];ring
      _ ≤ _ := Nat.mul_le_mul h e
      _ = _ := by rw [← f d];ring

lemma choose_scaled_bound (hd : d ≤ n) (ha : l+a ≤ k) (hk : k ≤ d)
    (h : (d:ℝ)^a * d.choose l ≤ C * d.choose k) :
    (n:ℝ)^a * n.choose l ≤ C * n.choose k := by
  have q : (0:ℝ) < d.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  apply le_of_mul_le_mul_right _ q
  have e : (n:ℝ)^a * n.choose l * d.choose k ≤ (d:ℝ)^a * d.choose l * n.choose k := by
    exact_mod_cast choose_scaled_ratio hd ha hk
  exact e.trans ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring))

lemma choose_scaled (hd : d ≤ n) (ha : a ≤ k) (hk : k ≤ d)
    (h : (d:ℝ)^a ≤ C * d.choose k) :
    (n:ℝ)^a ≤ C * n.choose k := by
  simpa using choose_scaled_bound (l:=0) (a:=a) (C:=C) hd (by omega) hk (by simpa)

def invRoot (n k : ℕ) : ℝ := 1 / √(n.choose k:ℝ)

lemma invRoot_nonneg (n k : ℕ) : 0 ≤ invRoot n k := by unfold invRoot; positivity

lemma invRoot_pos (h : k ≤ n) : 0 < invRoot n k :=
  one_div_pos.mpr (sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos h)))

@[simp] lemma invRoot_zero (n : ℕ) : invRoot n 0 = 1 := by simp [invRoot]

lemma invRoot_sq (n k : ℕ) : invRoot n k ^ 2 = 1 / (n.choose k:ℝ) := by
  rw [invRoot,div_pow,one_pow,sq_sqrt (by positivity)]

lemma invRoot_symm (h : k ≤ n) : invRoot n (n-k) = invRoot n k := by
  rw [invRoot,invRoot,Nat.choose_symm h]

lemma invRoot_le_one (h : k ≤ n) : invRoot n k ≤ 1 := by
  apply (sq_le_sq₀ (invRoot_nonneg _ _) (by norm_num)).mp
  rw [invRoot_sq,one_pow]
  have p : (1:ℝ) ≤ n.choose k := by exact_mod_cast (show 1 ≤ n.choose k from Nat.choose_pos h)
  exact (one_div_le_one_div_of_le (by norm_num) p).trans_eq (by norm_num)

lemma invRoot_middle (ha : a ≤ k) (hb : k+a ≤ n) :
    invRoot n k ≤ invRoot n a := by
  have p := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.choose_pos (by omega : a ≤ n))
  exact one_div_le_one_div_of_le (sqrt_pos.mpr p)
    (sqrt_le_sqrt (by exact_mod_cast Route.choose_middle ha hb))

lemma invRoot_bound {w : ℝ} (hk : k ≤ n) (hw : 0 ≤ w) (hc : 0 ≤ C)
    (he : w^2 ≤ C^2 * n.choose k) : w * invRoot n k ≤ C := by
  apply (sq_le_sq₀ (mul_nonneg hw (invRoot_nonneg _ _)) hc).mp
  rw [mul_pow,invRoot_sq,← mul_div_assoc,mul_one,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hk))]
  exact he

lemma invRoot_scaled (hd : d ≤ n) (ha : 2*a ≤ k) (hk : k ≤ d)
    (hc : 0 ≤ C) (he : (d:ℝ)^(2*a) ≤ C^2 * d.choose k) :
    (n:ℝ)^a * invRoot n k ≤ C := by
  apply invRoot_bound (hk.trans hd) (by positivity) hc
  rw [← pow_mul,Nat.mul_comm a]
  exact choose_scaled hd ha hk he

lemma invRoot_relative (hd : d ≤ n) (ha : l+2*a ≤ k) (hk : k ≤ d)
    (hc : 0 ≤ C) (he : (d:ℝ)^(2*a) * d.choose l ≤ C^2 * d.choose k) :
    (n:ℝ)^a * invRoot n k ≤ C * invRoot n l := by
  have p : (0:ℝ) < n.choose l := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply invRoot_bound (hk.trans hd) (by positivity) (mul_nonneg hc (invRoot_nonneg _ _))
  rw [← pow_mul,Nat.mul_comm a,mul_pow,invRoot_sq,← mul_div_assoc,mul_one,
    div_mul_eq_mul_div,le_div_iff₀ p]
  exact choose_scaled_bound hd ha hk he

/-- A common estimate for the central part of any interval. -/
lemma sum_middle {f : ℕ → ℝ} (hC : 0 ≤ C) (h : ∀ k ∈ Ico a b, f k ≤ C)
    (hs : b-a ≤ n) : ∑ k ∈ Ico a b, f k ≤ (n:ℝ)*C := by
  apply (sum_le_card_nsmul _ _ _ h).trans
  rw [nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hC

lemma sum_reflect (f : ℕ → ℝ) (ha : a ≤ l) (hl : l ≤ n)
    (hf : ∀ k ≤ n, f (n-k) = f k) :
    ∑ k ∈ Ico (n+1-l) (n+1-a), f k = ∑ k ∈ Ico a l, f k := by
  refine sum_bij' (fun k _ => n-k) (fun k _ => n-k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Ico] at hk ⊢
    dsimp only
    omega
  · intro k hk
    rw [mem_Ico] at hk ⊢
    dsimp only
    omega
  · intro k hk
    rw [mem_Ico] at hk
    dsimp only
    omega
  · intro k hk
    rw [mem_Ico] at hk
    dsimp only
    omega
  · intro k hk
    exact (hf _ (by rw [mem_Ico] at hk;omega)).symm

lemma sum_three_parts (f : ℕ → ℝ) (hb : b ≤ l) (ha : a ≤ l)
    (hl : 1 ≤ l) (hn : 2*l ≤ n) (hp : 0 ≤ f l)
    (hf : ∀ k ≤ n, f (n-k) = f k)
    (hg : ∀ k, l ≤ k → k+l ≤ n → f k ≤ f l) :
    ∑ k ∈ Ico b (n+1-a), f k ≤
      (∑ k ∈ Ico b l, f k) + (n:ℝ)*f l + ∑ k ∈ Ico a l, f k := by
  rw [← sum_Ico_consecutive f (show b ≤ n+1-l by omega) (by omega),
    ← sum_Ico_consecutive f hb (by omega),sum_reflect f ha (by omega) hf]
  apply add_le_add_right
  apply add_le_add_left
  exact sum_middle hp (fun k hk => hg k (mem_Ico.mp hk).1
    (by have := mem_Ico.mp hk;omega)) (by omega)

end Furedi.ExactFlow
