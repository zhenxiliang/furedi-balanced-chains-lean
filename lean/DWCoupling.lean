import DWVolumes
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

variable {C : Case} {J : Frame} {D : Base n m q h X long}
   (H : Sorted (Reserve.high h) D.book a b)
   (L : Accurate J n q h X long a b) (s : Sizing n m q h X)
   (hh : 400≤h) (margin : 80000≤C.jump*h)
   (ha : a≤q+1) (hb : b≤q+1)
   (E : MidExtras D.book (C.lo/100000) (C.hi/100000))
   (check : C.covers J)

include H L s hh margin ha hb E check
theorem packing :
    Nonempty {_p : H.flow.Separate // H.flow.Support} := by
  obtain ⟨⟨x,y⟩,g⟩ : (C.L.admitted J.rawL J.goalL (-J.au-unitError) (-J.al) ∧
      C.H.admitted J.rawH J.goalH (J.bl-unitError) J.bu) ∧ C.general := by
    simpa only [Case.covers,Bool.and_eq_true] using check
  have r : C.Screen h := ⟨hh,margin,g⟩
  have lo := L.low_grid H s hh _ ha hb x
  have hi := L.high_grid H s hh _ ha hb y
  have sup : H.flow.Support := H.axes.high_support400 hh E lo hi
    (fun i k _ => trim_ok (inspect_get r.low k))
    (fun i k _ => deep_ok ((Bool.and_eq_true _ _).mp (inspect_get r.high_ok k)).1)
  refine ⟨⟨H.axes.high_separate400 s hh E lo hi ?_,sup⟩⟩
  intro i z
  simp only [Reserve.lengths,Reserve.high,mem_Icc] at z
  obtain ⟨t,p,left,right⟩ := Case.locate (h:=h) r.good (d:=i) (by omega) (by omega)
  exact ⟨r.band p H.axes,show bottom h t.left ≤ i by unfold bottom;omega,
    show i≤limit h t.right by unfold limit;omega⟩

theorem solve_central (matchMid : ↥(lev n m) ≃ ↥(lev n (m+1))) (v : ∀ z, z.val ⊆ (matchMid z).val) :
    Nonempty (Inner.CentralPartition matchMid) := by
  obtain ⟨⟨sep,hx⟩⟩ := packing H L s hh margin ha hb E check
  exact s.from_axes_central (s.high_setup400 hh) H.axes hx sep matchMid v

theorem solve : BalancedMin n := by
  obtain ⟨matchMid,v⟩ := Inner.central_matching s.odd
  obtain ⟨C₀⟩ := solve_central H L s hh margin ha hb E check matchMid v
  exact C₀.balanced s.odd

end Chart

end
end Furedi.Outer.Design
