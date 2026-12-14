import PShift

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
variable {l u r k B N : ℕ} {x y z : ℝ}


namespace Panel
variable (C : Panel)

def xlo (u : ℕ) : ℤ :=
  max (-(C.nearHigh (whole+C.rl):ℤ)) ((C.nearLow (whole-u):ℤ)-Round.scale)
def xhi (l : ℕ) : ℤ :=
  max (-(C.nearLow (whole+C.ru):ℤ)) ((C.nearHigh (whole-l):ℤ)-Round.scale)
def ylo (l : ℕ) : ℤ :=
  max (-(C.nearHigh (whole+C.rl):ℤ)) ((C.nearLow (forwards C l):ℤ)-Round.scale)
def yhi (u : ℕ) : ℤ :=
  max (-(C.nearLow (whole+C.ru):ℤ)) ((C.nearHigh (backwards C u):ℤ)-Round.scale)
def lowWeight := if C.high then C.ml else C.mu
def highWeight := if C.high then C.mu else C.ml
def bot (l u : ℕ) : ℤ :=
  C.nearLow (whole+u) + pack C.lowWeight (C.xlo l) (C.ylo l) - loss
def top (l u : ℕ) : ℤ :=
  C.nearHigh (whole+l) + (pack C.highWeight (C.xhi u) (C.yhi u) + 1) + loss

namespace Fits
variable {C : Panel} (E : C.Fits n h X long) (s : Sizing n m q h X)
    (h₀ : 0 < i) (hi : i≤3*h)
    (a : val l ≤ (i:ℝ)/h) (b : (i:ℝ)/h ≤ val u)
include E

lemma radial :
    val (whole+C.rl) ≤ ((h+1:ℕ):ℝ)/h ∧ ((h+1:ℕ):ℝ)/h ≤ val (whole+C.ru) := by
  have t : (h:ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0<h by have := E.height;omega)).ne'
  rw [val_add,val_add,total,Nat.cast_add,Nat.cast_one,add_div,div_self t]
  exact ⟨add_le_add le_rfl E.inverse.1,add_le_add le_rfl E.inverse.2⟩

include s a b hi
lemma outside :
    real (C.nearLow (whole+u)) ≤ ratioAt n m (h+i) ∧
      ratioAt n m (h+i) ≤ real (C.nearHigh (whole+l)) := by
  have t : (h:ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0<h by have := E.height;omega)).ne'
  refine ⟨E.above s (by omega) ?_,E.below s (by omega) ?_⟩
  all_goals rw [val_add,total,Nat.cast_add,add_div,div_self t]
  · exact add_le_add le_rfl b
  exact add_le_add le_rfl a

omit hi a b in
lemma inner (i : ℕ) (l u : ℕ) (lo : val l ≤ (↑(h-i:ℕ):ℝ)/h)
    (up : (↑(h-i:ℕ):ℝ)/h ≤ val u) :
    signed (Max.max (-(C.nearHigh (whole+C.rl):ℤ)) ((C.nearLow u:ℤ)-Round.scale)) ≤
      coeff n m h i ∧
    coeff n m h i ≤ signed
      (Max.max (-(C.nearLow (whole+C.ru):ℤ)) ((C.nearHigh l:ℤ)-Round.scale)) := by
  have e := E.height
  rw [coeff,Round.max_eq,Round.max_eq,Round.neg,Round.neg,Round.sub,Round.sub,Round.one,
    int_nat,int_nat,int_nat,int_nat]
  exact ⟨max_le_max (neg_le_neg (E.below s (by omega) E.radial.1))
    (sub_le_sub (E.above s (by omega) up) le_rfl),
    max_le_max (neg_le_neg (E.above s (by omega) E.radial.2))
    (sub_le_sub (E.below s (by omega) lo) le_rfl)⟩

omit hi in
lemma first :
    signed (C.xlo l) ≤ coeff n m h i ∧ coeff n m h i ≤ signed (C.xhi u) := by
  have p := E.height
  have v : 0<(h:ℝ) := Nat.cast_pos.mpr (by omega)
  refine E.inner s i (whole-u) (whole-l) ?_ ?_
  all_goals rw [sub_ratio,val_cut,total,div_self v.ne']
  · exact max_le_max le_rfl (sub_le_sub le_rfl b)
  exact max_le_max le_rfl (sub_le_sub le_rfl a)

include h₀ in
omit hi in
lemma second :
    signed (C.ylo l) ≤ coeff n m h (slack long i) ∧ coeff n m h (slack long i) ≤ signed (C.yhi u) :=
  E.inner s _ _ _ (E.range_shift h₀ a b).1 (E.range_shift h₀ a b).2

end Fits
end Panel
end Panels

end
end Furedi.Outer.Design
