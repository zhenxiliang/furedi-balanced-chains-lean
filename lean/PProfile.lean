import PPulse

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
namespace Fits
variable {C : Panel} (E : C.Fits n h X long) (D : Base n m q h X long)
    (h₀ : 0 < i) (hi : i≤3*h)
    (a : val l ≤ (i:ℝ)/h) (b : (i:ℝ)/h ≤ val u)
include E D
lemma monotone :
    blend (val C.lowWeight) (coeff n m h i) (coeff n m h (slack long i)) ≤
      blend (share n q X) (coeff n m h i) (coeff n m h (slack long i)) ∧
    blend (share n q X) (coeff n m h i) (coeff n m h (slack long i)) ≤
      blend (val C.highWeight) (coeff n m h i) (coeff n m h (slack long i)) := by
  obtain ⟨lo,up⟩ := E.weight_bounds D
  rw [lowWeight,highWeight,E.same]
  cases long
  · simp only [Bool.false_eq_true,if_false]
    have t := order D (show i≤slack false i by simp [slack])
    exact ⟨change_weight t up,change_weight t lo⟩
  simp only [if_true]
  have t := order D (show slack true i ≤ i by simp [slack])
  unfold blend
  exact ⟨by linarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr lo)],
    by linarith only [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr up)]⟩

omit D E in
lemma unit :
    val C.lowWeight ≤ 1 ∧ val C.highWeight ≤ 1 := by
  have a : val C.ml ≤ 1 := (val_mono.mpr (min_le_left _ _)).trans_eq total
  have b : val C.mu ≤ 1 := (val_mono.mpr (min_le_left _ _)).trans_eq total
  unfold lowWeight highWeight
  split <;> exact ⟨by assumption,by assumption⟩

include h₀ hi a b
lemma envelope :
    signed (C.bot l u) ≤ psiRatio n q h X long i ∧
      psiRatio n q h X long i ≤ signed (C.top l u) := by
  have s := D.mid_size E.height
  have m := psi_tol D E.height h₀ (by have := s.width;omega)
  have g := E.monotone (i:=i) D
  have x := E.first s a b
  have y := E.second s h₀ a b
  have z := E.outside s hi a b
  have el := (estimate C.lowWeight (C.xlo l) (C.ylo l)).1
  have eu := (estimate C.highWeight (C.xhi u) (C.yhi u)).2
  have lower := (el.trans (mono_weight (val_pos _) (unit (C:=C)).1 x.1 y.1)).trans g.1
  have upper := g.2.trans ((mono_weight (val_pos _) (unit (C:=C)).2 x.2 y.2).trans eu)
  rw [bot,top,Round.sub,Round.add,Round.int_nat,Round.add,Round.add,Round.int_nat]
  exact ⟨(sub_le_sub (add_le_add z.1 lower) le_rfl).trans m.1,
    m.2.trans (add_le_add (add_le_add z.2 upper) le_rfl)⟩
end Fits
end Panel
end Panels

end
end Furedi.Outer.Design
