import DWBell
import HGBasic

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Sizing
variable (e : Sizing n m q h X)
include e

lemma params : FiniteTable.Params n m q h :=
  ⟨by have := e.start;omega,e.odd,e.cut,by have := e.height;omega,e.params_low,
    by have := e.near;omega⟩

lemma first : firstCount n q ≤ gapCount n q := e.diff q le_rfl (by omega)

lemma pay : firstCount n q ≤ n.choose (q+2)-n.choose (q+1) := by
  have f := e.diff (q+1) (by omega) le_rfl
  rw [Nat.add_sub_cancel] at f
  exact e.first.trans f

lemma base (a : if long then W n ≤ 2*X else 2*X ≤ W n) :
    Base n m q h X long :=
  ⟨e.params,e.split,e.rem,a,e.height,e.space,e.first,e.pay,e.spare⟩

end Sizing

def longMode (n X : ℕ) := decide (W n < 2*X)

theorem all_bases (hn : n=2*m+1) (start : 4203≤n) :
    Base n m (m-quotient n) (quotient n) (surplus n) (longMode n (surplus n)) := by
  apply (dimensions hn start).base
  unfold longMode
  split
  · next v => exact (of_decide_eq_true v).le
  next e => exact le_of_not_gt (fun v => e (decide_eq_true v))

lemma base_side (hn : n=2*m+1) (start : 4203≤n) :
    let h := quotient n
    40≤h ∧ 5*h^2≤2*n ∧ 44*n ≤ 100*(m-3*h-8) ∧ 50*h ≤ m :=
  let a := dimensions hn start
  ⟨a.height,a.near,a.safe,a.wide⟩

end
end Furedi.Outer.Design
