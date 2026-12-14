import PBlend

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


def slack (long : Bool) (i : ℕ) := i+1-2*long.toNat

def backwards (C : Panel) (u : ℕ) :=
  if C.high then whole+C.rl-u else whole-(u+C.ru)
def forwards (C : Panel) (l : ℕ) :=
  if C.high then whole+C.ru-l else whole-(l+C.rl)

lemma shiftBy (h i : ℕ) (long : Bool) (hi : 0 < i) :
    (↑(h-slack long i:ℕ):ℝ) = max 0
      (if long then ((h:ℝ)+1)-i else (h:ℝ)-(i+1)) := by
  cases long with
  | false =>
    simp only [slack,Bool.toNat_false,Bool.false_eq_true,if_false,mul_zero,Nat.sub_zero]
    rcases le_total (i+1) h with t|t
    · rw [Nat.cast_sub t,Nat.cast_add,Nat.cast_one,max_eq_right]
      exact sub_nonneg.mpr (by exact_mod_cast t)
    rw [Nat.sub_eq_zero_of_le t,Nat.cast_zero,max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast t)
  | true =>
    simp only [slack,Bool.toNat_true,if_true,mul_one]
    rw [show h-(i+1-2)=h+1-i by omega]
    rcases le_total i (h+1) with t|t
    · rw [Nat.cast_sub t,Nat.cast_add,Nat.cast_one,max_eq_right]
      exact sub_nonneg.mpr (by exact_mod_cast t)
    rw [Nat.sub_eq_zero_of_le t,Nat.cast_zero,max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast t)

lemma sub_ratio (a b h : ℕ) :
    (↑(a-b:ℕ):ℝ) / h = max 0 ((a:ℝ)/h-b/h) := by
  rw [←sub_div]
  rcases le_total b a with e|e
  · rw [Nat.cast_sub e,max_eq_right (div_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr e)) (Nat.cast_nonneg _))]
  rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero,zero_div,max_eq_left]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr e)) (Nat.cast_nonneg _)

namespace Panel.Fits
variable {C : Panel} (E : C.Fits n h X long)
include E

lemma range_shift (pos : 0 < i) (v : val l ≤ (i:ℝ)/h) (w : (i:ℝ)/h ≤ val u) :
    val (backwards C u) ≤ (↑(h-slack long i:ℕ):ℝ)/h ∧
    (↑(h-slack long i:ℕ):ℝ)/h ≤ val (forwards C l) := by
  have p : (0:ℝ)<h := by have := E.height;exact_mod_cast show 0<h by omega
  rw [shiftBy _ _ _ pos,←max_div_div_right p.le,zero_div,backwards,forwards,E.same]
  cases long
  · simp only [Bool.false_eq_true,if_false,val_cut,val_add,total,sub_div,add_div,div_self p.ne']
    exact ⟨max_le_max le_rfl (sub_le_sub le_rfl (add_le_add w E.inverse.2)),
      max_le_max le_rfl (sub_le_sub le_rfl (add_le_add v E.inverse.1))⟩
  simp only [if_true,val_cut,val_add,total,sub_div,add_div,div_self p.ne']
  exact ⟨max_le_max le_rfl (sub_le_sub (add_le_add le_rfl E.inverse.1) w),
    max_le_max le_rfl (sub_le_sub (add_le_add le_rfl E.inverse.2) v)⟩

end Panel.Fits
end Panels

end
end Furedi.Outer.Design
