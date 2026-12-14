import NCExp

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

lemma upper_rare (hp : p≤1/8) : normalizer p (7*log 2) ≤ exp (4*log 2+7/128) := by
  have e (k : ℕ) : exp (k*log 2) = 2^k := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  unfold normalizer
  rw [exp_add]
  have e7 : exp (7*log 2) = 128 := by have z := e 7;norm_num at z; exact z
  have e4 : exp (4*log 2) = 16 := by have z := e 4;norm_num at z; exact z
  rw [e7,e4]
  linarith [add_one_le_exp (7/128)]

lemma lower_rare (hp : 1/8≤p) : normalizer (1-p) 1 ≤ exp (92/100) := by
  have e := add_one_le_exp (-(4/100))
  have r := mul_self_le_mul_self (show (0:ℝ)≤-(4/100)+1 by norm_num) e
  rw [←exp_add] at r
  have m := mul_le_mul_of_nonneg_left r (exp_pos 1).le
  rw [←exp_add,show (1:ℝ)+(-(4/100)+-(4/100))=92/100 by norm_num] at m
  have u := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (show 1≤exp 1 by
    linarith [exp_lower]))
  unfold normalizer
  linarith only [m,u,exp_lower]

omit [Fintype Ω] in
lemma fraction_nn (Z : Ω → α → Prop) (T : Finset α) (w : Ω) :
    0≤fraction Z T w := by
  exact div_nonneg (sum_nonneg fun i _ => by unfold indicator;split <;> norm_num)
    (Nat.cast_nonneg _)

omit [Fintype Ω] in
lemma fraction_le (Z : Ω → α → Prop) (T : Finset α) (w : Ω) : fraction Z T w ≤ 1 := by
  exact div_le_one_of_le₀ (by
    have h := sum_le_sum (s:=T) (f:=fun i => indicator (Z w i)) (g:=fun _ => (1:ℝ))
      (fun i _ => by dsimp only [indicator];split <;> norm_num)
    simpa [mass] using h) (Nat.cast_nonneg _)

lemma Cylinder.rare (h : Cylinder μ Z s p) (a : T⊆s) {U : Finset α} (b : U⊆s)
    (hn : 0<n) (l : 43*n ≤ 100*T.card) (u : 43*121*n ≤ 200*U.card) :
    μ.prob (fun w => 95/100 < fraction Z T w - fraction Z U w) ≤ exp (-(76*(n:ℝ)/100)) := by
  rcases le_total p (1/8) with hp|hp
  · have pos : 0 < (T.card:ℝ) := by exact_mod_cast show 0<T.card by omega
    refine le_trans (μ.prob_le ?_)
      ((h.cut a (show 0≤7*log 2 by linarith [log_lower]) (upper_rare hp) (95/100)).trans ?_)
    · intro w v
      apply (le_div_iff₀' pos).mp
      change 95/100 ≤ fraction Z T w
      linarith only [v,fraction_nn Z U w]
    rw [exp_le_exp]
    have k : 43*(n:ℝ) ≤ 100*T.card := by exact_mod_cast l
    linarith only [k, mul_le_mul_of_nonneg_left log_lower pos.le, pos]
  have pos : 0 < (U.card:ℝ) := by exact_mod_cast show 0<U.card by omega
  refine le_trans (μ.prob_le ?_)
    ((h.complement.cut b zero_le_one (lower_rare hp) (95/100)).trans ?_)
  · intro w v
    rw [opposite]
    have g : mass Z U w ≤ (U.card:ℝ) * (5/100) :=
      (div_le_iff₀' pos).mp (by linarith only [v,fraction_le Z T w] :
        fraction Z U w ≤ 5/100)
    linarith only [g]
  rw [exp_le_exp]
  have k : 43*121*(n:ℝ) ≤ 200*U.card := by exact_mod_cast u
  linarith only [k,pos]

end
end Furedi.Concentration
