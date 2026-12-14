import PPatch
import IMTurning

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


lemma extrema (D : Base n m q h X long) (t : Turns D.book a b) (k : ℕ) :
    psiRatio n q h X long a ≤ psiRatio n q h X long k ∧
    psiRatio n q h X long k ≤ psiRatio n q h X long b := by
  have u := Middle.Walk.minimum t k
  have v := Middle.Walk.maximum t k
  have aa := Middle.Walk.cast D a
  have bb := Middle.Walk.cast D b
  have cc := Middle.Walk.cast D k
  have l : psi n q h X long a ≤ psi n q h X long k := by omega
  have r : psi n q h X long k ≤ psi n q h X long b := by omega
  have w := Nat.cast_nonneg (α:=ℝ) (W n)
  exact ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr l) w,
    div_le_div_of_nonneg_right (Int.cast_le.mpr r) w⟩

namespace Panel
variable (C : Panel)

def frame (pieces x y : ℕ) : Chart.Frame where
  l₀ := 1100
  l₁ := 1300
  r₀ := 8740
  r₁ := 8930
  al := (C.boxOf 130000 400 49).lo
  au := (C.focus pieces x).hi
  bl := (C.focus pieces y).lo
  bu := (C.boxOf 893000 400 47).hi
  low t := (C.focus pieces t).lo
  high t := (C.focus pieces t).hi

namespace Fits
variable {C : Panel} (E : C.Fits n h X long) (D : Base n m q h X long)
    (c : Turns D.book a b) (w : Medium.Zone h a b)
include E D

omit D in
lemma near_index (l : 0<k) (hl : k*h ≤ 10000*i) (hr : 10000*i ≤ u*h) (hh : u≤10000) :
    0 < i ∧ i≤3*h ∧ val (k*100) ≤ (i:ℝ)/h ∧ (i:ℝ)/h ≤ val (u*100) := by
  have t := E.height
  have d : 0<(h:ℝ) := Nat.cast_pos.mpr (by omega)
  have p := Nat.mul_le_mul_right h l
  have z := hr.trans (Nat.mul_le_mul_right h hh)
  rw [scale100,scale100,div_le_div_iff₀ (by norm_num) d,div_le_div_iff₀ d (by norm_num)]
  exact ⟨by omega,by omega,by exact_mod_cast hl.trans_eq (Nat.mul_comm _ _),
    by exact_mod_cast (Nat.mul_comm i _).trans_le hr⟩

include w
lemma a_lower :
    signed (C.boxOf 130000 400 49).lo ≤ psiRatio n q h X long a := by
  obtain ⟨t,z,l,u⟩ := E.near_index (by decide) w.left_lo w.left_hi (by decide)
  exact (E.boxes D 130000 400 49 t z l u).1

lemma b_upper :
    psiRatio n q h X long b ≤ signed (C.boxOf 893000 400 47).hi := by
  obtain ⟨t,z,l,u⟩ := E.near_index (by decide) w.right_lo w.right_hi (by decide)
  have x : 893000 - 400*(47+1) ≤ 8740*100 := by decide
  exact (E.boxes D 893000 400 47 t z ((val_mono.mpr x).trans l) u).2

include c in
theorem accurate (pieces : ℕ) (x y : ℕ) (a0 : x≤30000) (b0 : y≤30000) :
    Chart.Accurate (C.frame pieces x y) n q h X long a b := by
  refine ⟨⟨w.left_lo,w.left_hi⟩,⟨w.right_lo,w.right_hi⟩,
    ⟨E.a_lower D w, (extrema D c _).1.trans (E.query D pieces _ a0).2⟩,
    ⟨(E.query D pieces _ b0).1.trans (extrema D c _).2,E.b_upper D w⟩,?_⟩
  exact fun i _ v => E.query D pieces i v

end Fits
end Panel
end Panels

end
end Furedi.Outer.Design
