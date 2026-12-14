import DWTall
import DWCoupling
import HGHighExtras
import HGHighSigns

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Chart
open Round
variable {f g : ℕ → ℕ} {a b l u d e P k : ℕ}

def fixed : Case where
  L := lowTall
  H := highTall
  lo := 480
  hi := 610
  jump := 8
  bins := [
    ⟨0,200,7344⟩,
    ⟨200,400,7244⟩,
    ⟨400,600,7144⟩,
    ⟨600,800,7044⟩,
    ⟨800,1000,6944⟩,
    ⟨1000,1200,6844⟩,
    ⟨1200,1400,6744⟩,
    ⟨1400,1600,6703⟩,
    ⟨1600,1800,6663⟩,
    ⟨1800,2000,6563⟩,
    ⟨2000,2200,6829⟩,
    ⟨2200,2400,6794⟩,
    ⟨2400,2600,6981⟩,
    ⟨2600,2800,7065⟩,
    ⟨2800,3000,7650⟩,
    ⟨3000,3200,7769⟩,
    ⟨3200,3400,8189⟩,
    ⟨3400,3600,8620⟩,
    ⟨3600,3800,8938⟩,
    ⟨3800,4000,9167⟩,
    ⟨4000,4200,9167⟩,
    ⟨4200,4400,9167⟩,
    ⟨4400,4600,9167⟩]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 40000000 in
theorem fixed_ok : fixed.general := by decide +kernel

theorem all_ok : fixed.covers tall := by
  rw [Case.covers,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨approve_low,approve_high⟩,fixed_ok⟩

theorem high_central (D : Base n m q h X long) (hh : 10000≤h)
    (bijection : ↥(lev n m) ≃ ↥(lev n (m+1)))
    (links : ∀ z, z.val ⊆ (bijection z).val) : Nonempty (Inner.CentralPartition bijection) := by
  obtain ⟨a,b,T,H⟩ := D.high_sorted hh
  have K := D.high_additions hh
  have w : MidExtras D.book (fixed.lo/100000) (fixed.hi/100000) := by
    change MidExtras D.book ((480:ℝ)/100000) ((610:ℝ)/100000)
    refine ⟨K.cap,?_,?_⟩
    · rw [show (480:ℝ)/100000=48/10000 by norm_num]
      exact K.lower
    rw [show (610:ℝ)/100000=61/10000 by norm_num]
    exact K.upper
  have s := D.high_size hh
  have u := s.width
  have v := T.left_hi
  have t := T.right_hi
  exact solve_central H (tall_ready D hh T) s (by omega)
    (by change 80000≤8*h;omega) (by omega) (by omega) w all_ok bijection links

theorem high_minimum (D : Base n m q h X long) (hh : 10000≤h) : BalancedMin n := by
  obtain ⟨π₁,v⟩ := Inner.central_matching D.params.odd
  obtain ⟨p⟩ := high_central D hh π₁ v
  exact p.balanced D.params.odd

end Chart
end
end Furedi.Outer.Design
