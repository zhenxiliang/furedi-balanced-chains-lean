import RWCostScale

/-!
# A uniform majorant for the correction from a single source rank

No hypergeometric tail evaluation is needed. Keep the first five
summands, then use the middle of one of the two binomial profiles.
The arithmetic gap condition prevents both factors from being near
their upper boundaries at the same index.
-/
namespace Furedi.ExactFlow.SingleZone
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {n u r v i k : ℕ} {w : ℝ}

def term (n u r : ℕ) (w : ℝ) (i : ℕ) : ℝ :=
  w * invRoot u (u+1-r+i) * pairFactor (n-(u+1)) i

def majorant (n u r : ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ range (min r (n-(u+1))), term n u r w i

lemma term_nonneg (n u r : ℕ) (hw : 0 ≤ w) (i : ℕ) :
    0 ≤ term n u r w i :=
  mul_nonneg (mul_nonneg hw (invRoot_nonneg _ _)) (pairFactor_nonneg _ _)

lemma majorant_nonneg (n u r : ℕ) (hw : 0 ≤ w) :
    0 ≤ majorant n u r w :=
  sum_nonneg (fun i _ => term_nonneg _ _ _ hw i)

private lemma early_pair (hv : 124 ≤ v) (hi : i < 5) :
    pairFactor v i ≤ if i = 0 then 11/10 else 1/5 := by
  have he : invRoot v (i+1) ≤ 1/10 :=
    (invRoot_middle (a := 1) (by omega) (by omega)).trans (one hv)
  rw [pairFactor]
  split
  next h =>
    subst i
    rw [invRoot_zero]
    linarith only [he]
  next h =>
    have hi' : invRoot v i ≤ 1/10 :=
      (invRoot_middle (a := 1) (by omega) (by omega)).trans (one hv)
    linarith only [he,hi']

private lemma late_pair (hv : i+11 ≤ v) (hi : 10 ≤ i) :
    pairFactor v i ≤ 2*invRoot v 10 := by
  rw [pairFactor,two_mul]
  exact add_le_add (invRoot_middle hi (by omega)) (invRoot_middle (by omega) hv)

private lemma crude_pair (hi : i < v) : pairFactor v i ≤ 2 := by
  rw [pairFactor]
  linarith only [invRoot_le_one hi.le,invRoot_le_one (show i+1 ≤ v from hi)]

variable (H : SingleZone n u r) (hw : 0 ≤ w) (hs : w^2 ≤ (17/640) * (n:ℝ)^3)
include H hw hs

lemma first : w * invRoot u r ≤ 13/50 := by
  have hg := H.gap
  have hr := H.start
  exact (mul_le_mul_of_nonneg_left (invRoot_middle (a := 4) (by omega) hg) hw).trans
    (four H.base H.low hw hs)

lemma early (hi : i < 5) :
    term n u r w i ≤ 11/200 * (if i = 0 then 11/10 else 1/5) := by
  have hg := H.gap
  have hr := H.start
  have e : invRoot u (u+1-r+i) ≤ invRoot u 5 := invRoot_middle (by omega) (by omega)
  exact mul_le_mul ((mul_le_mul_of_nonneg_left e hw).trans (five H.base H.low hw hs))
    (early_pair H.dual hi) (pairFactor_nonneg _ _) (by norm_num)

lemma late (hi : 5 ≤ i) (hi' : i < min r (n-(u+1))) :
    term n u r w i ≤ (1/25)/(n:ℝ) := by
  have hd := H.dual
  have hg := H.gap
  have hr := H.start
  have ha := H.endGap
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ hn,mul_comm _ (n:ℝ),term,← mul_assoc,← mul_assoc]
  by_cases hc : (u+1-r+i)+10 ≤ u
  · have em : invRoot u (u+1-r+i) ≤ invRoot u 10 :=
      invRoot_middle (by omega) hc
    have e := (mul_le_mul_of_nonneg_left em
      (mul_nonneg hn.le hw)).trans (ten H.base H.low hw hs)
    have p := crude_pair (show i < n-(u+1) by omega)
    exact (mul_le_mul e p (pairFactor_nonneg _ _) (by norm_num)).trans_eq (by norm_num)
  have em : invRoot u (u+1-r+i) ≤ 1 := invRoot_le_one (by omega)
  have ep : pairFactor (n-(u+1)) i ≤ 2 * invRoot (n-(u+1)) 10 :=
    late_pair (by omega) (by omega)
  have e := mul_le_of_le_one_right (mul_nonneg hn.le hw) em
  apply (mul_le_mul e ep (pairFactor_nonneg _ _) (mul_nonneg hn.le hw)).trans
  linarith only [ten H.dual H.high hw hs]

lemma bound : majorant n u r w ≤ 3/20 := by
  have hd := H.dual
  have hr := H.start
  have a : ∑ i ∈ range 5, term n u r w i ≤ 11/100 := by
    refine (sum_le_sum (fun i hi => H.early hw hs (mem_range.mp hi))).trans ?_
    norm_num [sum_range_succ]
  have b : ∑ i ∈ Ico 5 (min r (n-(u+1))), term n u r w i ≤ (n:ℝ) * ((1/25)/n) := by
    refine sum_middle (by positivity) ?_ (by omega)
    intro i hi
    exact H.late hw hs (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [mul_div_cancel₀ _ hn] at b
  unfold majorant
  rw [← sum_range_add_sum_Ico _ (show 5 ≤ min r (n-(u+1)) by omega)]
  linarith only [a,b]

end
end Furedi.ExactFlow.SingleZone
