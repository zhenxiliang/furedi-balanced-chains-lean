import PCoeff

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Panels
open Round Rewire
variable {a b l u r k B N : ℕ} {x y z : ℝ}


lemma clip_left (a : ℕ) :
    val (min whole (a*100/46)) ≤ min 1 (val a/(46/100)) := by
  rw [val_min,total]
  refine min_le_min le_rfl ?_
  have t : ((a*100/46:ℕ):ℝ)*46 ≤ (a:ℝ)*100 := by
    exact_mod_cast Nat.div_mul_le_self (a*100) 46
  unfold val
  linarith only [t]

lemma clip_right (a : ℕ) :
    min 1 (val a/(45/100)) ≤ val (min whole (roundUp (a*100) 45)) := by
  rw [val_min,total]
  refine min_le_min le_rfl ?_
  have t : (a:ℝ)*100 ≤ (roundUp (a*100) 45:ℝ)*45 := by
    exact_mod_cast (roundUp_bounds (a*100) (by decide : 0<45)).1
  unfold val
  linarith only [t]

lemma small_pool (D : Base n m q h X long) (hh : 400≤h) :
    100*n.choose (q-1) ≤ 46*W n := by
  have e : real (Medium.rhi 10000) ≤ 46/100 := by
    have f : Medium.rhi 10000 ≤ 46*10^16 := by decide +kernel
    apply le_trans (b:=real (46*10^16)) _ (by norm_num [real,Round.scale])
    exact div_le_div_of_nonneg_right (by exact_mod_cast f) sp.le
  have t := ((D.mid_size hh).mid_rank_bounds hh (i:=h+1) (a:=10000) (b:=10025)
    (by omega) (by omega) (by omega)).2.trans e
  rw [ratioAt,layerSize,show m-(h+1)=q-1 by have := D.params.cut;omega,
    div_le_iff₀ (Nat.cast_pos.mpr (width_pos _))] at t
  exact_mod_cast (show 100*(n.choose (q-1):ℝ) ≤ 46*(W n:ℝ) by linarith only [t])

namespace Panel.Fits
variable {C : Panel} (E : C.Fits n h X long) (D : Base n m q h X long)
include E D

lemma pay_first : ((firstCount n q:ℝ)/W n) ≤ val C.ru := by
  have e : (h:ℝ)*firstCount n q ≤ W n := by exact_mod_cast D.first_small E.height
  have t := E.height
  apply le_trans _ E.inverse.2
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (width_pos n))
    (Nat.cast_pos.mpr (by omega : 0<h)),one_mul,mul_comm]
  exact e

lemma amount :
    val (C.xl-C.ru) ≤ ((exchange n X - firstCount n q:ℕ):ℝ)/W n ∧
    ((exchange n X - firstCount n q:ℕ):ℝ)/W n ≤ val C.xu := by
  obtain ⟨a,b⟩ := E.x_range D
  have z := E.pay_first D
  refine ⟨?_,le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)) b⟩
  rw [val_cut,max_le_iff]
  refine ⟨by positivity,?_⟩
  apply le_trans (sub_le_sub a z)
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rcases le_total (firstCount n q) (exchange n X) with e|e
  · rw [Nat.cast_sub e]
  exact le_trans (sub_nonpos.mpr (Nat.cast_le.mpr e)) (Nat.cast_nonneg _)

lemma weight_bounds : val C.ml ≤ share n q X ∧ share n q X ≤ val C.mu := by
  have a := D.pool_pos
  have w := width_pos n
  have e : (45:ℝ)*W n ≤ 100*n.choose (q-1) := by exact_mod_cast D.pool_large E.height
  have f : (100:ℝ)*n.choose (q-1) ≤ 46*W n := by exact_mod_cast small_pool D E.height
  have er : (45:ℝ)/100 ≤ (n.choose (q-1):ℝ)/W n := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [e]
  have fr : (n.choose (q-1):ℝ)/W n ≤ 46/100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [f]
  rw [D.share_eq,← div_div_div_cancel_right₀ (c:=(W n:ℝ))
    (by positivity)]
  exact ⟨(clip_left _).trans (min_le_min le_rfl
    (div_le_div₀ (by positivity) (E.amount D).1 (by positivity) fr)),
    (min_le_min le_rfl (div_le_div₀ (val_pos _) (E.amount D).2 (by norm_num) er)).trans (clip_right _)⟩

end Panel.Fits
end Panels

end
end Furedi.Outer.Design
