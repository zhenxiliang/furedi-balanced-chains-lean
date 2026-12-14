import DWCensus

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

def tall : Frame where
  l₀ := 1188
  l₁ := 1204
  r₀ := 8810
  r₁ := 8835
  al := pl 1188 1204
  au := pu 1188 1204
  bl := pl 8810 8835
  bu := pu 8810 8835
  low i := pl (i-1) i
  high i := pu (i-1) i

theorem tall_ready (D : Base n m q h X long) (hh : 10000≤h) (w : Tight h a b) :
    Accurate tall n q h X long a b := by
  refine ⟨⟨w.left_lo,w.left_hi⟩,⟨w.right_lo,w.right_hi⟩,
    D.psi_bounds hh (by have := w.left_lo;omega) w.left_lo w.left_hi (by decide),
    D.psi_bounds hh (by have := w.right_lo;omega) w.right_lo w.right_hi (by decide),?_⟩
  intro i t c
  obtain ⟨l,u,z⟩ := brackets hh t
  exact D.psi_bounds hh z l u c

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

def lowTall : Atlas where
  parts := 400
  whole := 32
  table := [
    ⟨0,39,1188,1570⟩,
    ⟨33,74,1356,1763⟩,
    ⟨68,109,1574,1939⟩,
    ⟨103,144,1767,2102⟩,
    ⟨138,180,1942,2256⟩,
    ⟨173,215,2106,2401⟩,
    ⟨209,250,2259,2540⟩,
    ⟨244,286,2404,2673⟩,
    ⟨280,321,2543,2802⟩,
    ⟨315,357,2676,2926⟩,
    ⟨351,393,2805,3047⟩,
    ⟨386,429,2929,3166⟩,
    ⟨422,464,3051,3281⟩,
    ⟨458,500,3169,3395⟩,
    ⟨494,536,3285,3506⟩,
    ⟨530,573,3398,3616⟩,
    ⟨566,609,3510,3724⟩,
    ⟨603,645,3620,3831⟩,
    ⟨639,682,3728,3937⟩,
    ⟨675,718,3835,4041⟩,
    ⟨712,755,3941,4145⟩,
    ⟨749,792,4046,4249⟩,
    ⟨785,829,4150,4352⟩,
    ⟨822,866,4253,4454⟩,
    ⟨859,903,4356,4556⟩,
    ⟨896,940,4459,4658⟩,
    ⟨933,977,4561,4760⟩,
    ⟨971,1014,4664,4863⟩,
    ⟨1008,1052,4766,4965⟩,
    ⟨1046,1090,4868,5068⟩,
    ⟨1083,1127,4971,5171⟩,
    ⟨1121,1165,5074,5276⟩,
    ⟨1159,1204,5178,5318⟩,
    ⟨1188,1204,5283,5318⟩]

def highTall : Atlas where
  parts := 400
  whole := 20
  table := [
    ⟨8810,9565,5301,5423⟩,
    ⟨9417,9817,5406,5530⟩,
    ⟨9716,10016,5513,5637⟩,
    ⟨9935,10206,5621,5747⟩,
    ⟨10123,10405,5730,5858⟩,
    ⟨10318,10616,5841,5971⟩,
    ⟨10524,10840,5954,6086⟩,
    ⟨10743,11079,6069,6204⟩,
    ⟨10975,11336,6187,6325⟩,
    ⟨11224,11613,6309,6450⟩,
    ⟨11493,11914,6433,6580⟩,
    ⟨11783,12245,6562,6714⟩,
    ⟨12102,12613,6697,6855⟩,
    ⟨12454,13030,6837,7003⟩,
    ⟨12849,13509,6985,7162⟩,
    ⟨13300,14079,7143,7333⟩,
    ⟨13829,14784,7314,7523⟩,
    ⟨14472,15723,7502,7739⟩,
    ⟨15297,17166,7717,8004⟩,
    ⟨16477,20940,7978,8394⟩,
    ⟨18684,30001,8355,8835⟩]

theorem approve_low : lowTall.admitted tall.rawL tall.goalL (-tall.au-unitError) (-tall.al) := by
  decide +kernel

theorem approve_high : highTall.admitted tall.rawH tall.goalH (tall.bl-unitError) tall.bu := by
  decide +kernel

end Chart
end
end Furedi.Outer.Design
