import GMExtras
import DWCoupling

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


def whole : ℕ := 10^6
def val (a : ℕ) : ℝ := (a:ℝ)/10^6

lemma val_mono {a b : ℕ} : val a ≤ val b ↔ a ≤ b := by
  rw [val,val,div_le_div_iff_of_pos_right (by norm_num),Nat.cast_le]

lemma val_pos (a : ℕ) : 0≤val a := by unfold val;positivity
lemma total : val whole = 1 := by norm_num [val,whole]
lemma scale100 (a : ℕ) : val (a*100) = (a:ℝ)/10000 := by unfold val;push_cast;ring
lemma val_add (a b : ℕ) : val (a+b) = val a + val b := by rw [val,val,val,Nat.cast_add,add_div]
lemma val_sub {a b : ℕ} (h : b≤a) : val (a-b) = val a-val b := by
  rw [val,val,val,Nat.cast_sub h,sub_div]
lemma val_cut (a b : ℕ) : val (a-b) = max 0 (val a-val b) := by
  rcases le_total b a with e|e
  · rw [val_sub e,max_eq_right (sub_nonneg.mpr (val_mono.mpr e))]
  rw [max_eq_left (sub_nonpos.mpr (val_mono.mpr e)),Nat.sub_eq_zero_of_le e]
  simp [val]

lemma val_min (a b : ℕ) : val (min a b) = min (val a) (val b) := by
  rcases le_total a b with e|e
  · rw [min_eq_left e,min_eq_left (val_mono.mpr e)]
  rw [min_eq_right e,min_eq_right (val_mono.mpr e)]

/-- A cell in (height, surplus divided by width) with sign of the offset. -/
structure Panel where
  lo : ℕ
  hi : ℕ
  start : ℕ
  stop : ℕ
  high : Bool

namespace Panel
variable (C : Panel)
def rl := whole/C.hi
def ru := roundUp whole C.lo
def cl := 785398*(whole^2)^2 / (whole^2+C.stop*C.ru)^2
def cu := roundUp (785510*(whole^2)^2) ((whole^2+C.start*C.rl)^2)
def xl := if C.high then whole-C.stop else C.start
def xu := if C.high then whole-C.start else C.stop
def ml := min whole ((C.xl-C.ru)*100/46)
def mu := min whole (roundUp (C.xu*100) 45)
def jump := roundUp 80000 C.lo

structure Fits (C : Panel) (n h X : ℕ) (long : Bool) : Prop where
  min : 400 ≤ C.lo
  lower : C.lo ≤ h
  upper : h ≤ C.hi
  low : val C.start ≤ (X:ℝ)/W n
  up : (X:ℝ)/W n ≤ val C.stop
  max : C.stop≤whole
  same : C.high = long

namespace Fits
variable {C : Panel} (E : C.Fits n h X long)
include E

lemma height : 400≤h := E.min.trans E.lower
lemma start_le : C.start≤C.stop := val_mono.mp (E.low.trans E.up)
lemma inverse : val C.rl ≤ 1/(h:ℝ) ∧ 1/(h:ℝ) ≤ val C.ru := by
  have a := E.height
  have l := E.min
  have u : C.rl*h ≤ whole := (Nat.mul_le_mul_left _ E.upper).trans (Nat.div_mul_le_self _ _)
  have v : whole ≤ C.ru*h := (roundUp_bounds _ (by omega : 0<C.lo)).1.trans
    (Nat.mul_le_mul_left _ E.lower)
  have hp : (0:ℝ)<h := Nat.cast_pos.mpr (by omega)
  rw [val,val,div_le_div_iff₀ (by norm_num) hp,div_le_div_iff₀ hp (by norm_num),one_mul]
  exact ⟨by unfold whole at u;exact_mod_cast u,by unfold whole at v;exact_mod_cast v⟩

lemma jump : 80000≤C.jump*h := (roundUp_bounds _ (show 0<C.lo by have := E.min;omega)).1.trans
  (Nat.mul_le_mul_left _ E.lower)

lemma x_range (D : Base n m q h X long) :
    val C.xl ≤ (exchange n X:ℝ)/W n ∧ (exchange n X:ℝ)/W n ≤ val C.xu := by
  have wp : (0:ℝ)<W n := Nat.cast_pos.mpr (width_pos n)
  have e : X≤W n := by
    have h := E.up.trans (val_mono.mpr E.max)
    rw [total,div_le_iff₀ wp,one_mul,Nat.cast_le] at h
    exact h
  have mode := D.mode
  rw [←E.same] at mode
  unfold xl xu exchange
  rw [Nat.cast_min,←min_div_div_right wp.le,Nat.cast_sub e,sub_div,div_self wp.ne']
  split
  · next v =>
    rw [val_sub E.max,val_sub (E.start_le.trans E.max),total]
    have p : W n≤2*X := by simpa [v] using mode
    have h : 1≤2*((X:ℝ)/W n) := by
      rw [←mul_div_assoc,le_div_iff₀ wp,one_mul]
      exact_mod_cast p
    rw [min_eq_right (by linarith only [h])]
    exact ⟨sub_le_sub le_rfl E.up,sub_le_sub le_rfl E.low⟩
  next v =>
    have h : 2*((X:ℝ)/W n) ≤ 1 := by
      rw [←mul_div_assoc,div_le_iff₀ wp,one_mul]
      exact_mod_cast (show 2*X≤W n by simpa [v] using mode)
    rw [min_eq_left (by linarith only [h])]
    exact ⟨E.low,E.up⟩

end Fits
end Panel
end Panels

end
end Furedi.Outer.Design
