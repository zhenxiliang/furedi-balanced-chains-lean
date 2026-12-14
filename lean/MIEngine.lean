import MIWorld
import IMEvaluate
import RWCoarse

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Middle
open Rewire
variable {L U a b j t : ℕ} {I J : Band}

/-- Each successful test extends every prescribed middle matching,
for every actual integer central index in this interval. -/
def Meets (h : ℕ) (phase : Bool) (L U : ℕ) : Prop :=
  ∀ {n m q X : ℕ}, Sizing n m q h X → Base n m q h X phase → h < 400 →
    L ≤ m+1 → m+1 ≤ U →
    ∀ e : ↥(lev n m) ≃ ↥(lev n (m+1)), (∀ x, x.val ⊆ (e x).val) →
      Nonempty (Inner.CentralPartition e)

def admissible (h : ℕ) (phase : Bool) (L U : ℕ) :=
  review h phase L U (curve L U) (grad L U) (remainder h L U phase)
def record (h : ℕ) (phase : Bool) (L U : ℕ) :=
  evaluate h phase L U (curve L U) (grad L U) (remainder h L U phase)
def test (h : ℕ) (phase : Bool) (L U boxes : ℕ) :=
  (record h phase L U).quick h (2*L-1) (2*U-1) boxes boxes

def vacuous (h : ℕ) (phase : Bool) (L U : ℕ) : Bool :=
  decide ((remainder h L U phase).hi < (remainder h L U phase).lo)

lemma empty_leaf (h : ℕ) (phase : Bool) (L U : ℕ) (p : vacuous h phase L U) :
    Meets h phase L U := by
  intro n m q X s D _ a b
  exact (not_lt.mpr (compatible s D a b) (of_decide_eq_true p)).elim

lemma quick_leaf (h : ℕ) (phase : Bool) (L U boxes : ℕ)
    (t : admissible h phase L U) (z : test h phase L U boxes) :
    Meets h phase L U := by
  intro n m q X s D hh a b
  obtain ⟨F,A,C⟩ := evaluate_sound s D hh (inputs s D a b) t
  have l : 1≤L := of_decide_eq_true ((Bool.and_eq_true _ _).mp t).1
  exact C.quick_central (domain s (by omega) l a b) s z

lemma join {phase : Bool} {v : ℕ} (l : Meets h phase L v)
    (u : Meets h phase (v+1) U) : Meets h phase L U := by
  intro n m q X s D hh a b
  rcases le_or_gt (m+1) v with p|p
  · exact l s D hh a p
  exact u s D hh p b

def Whole (h : ℕ) := ∀ phase, Meets h phase (max 2102 (leftM h)) (rightM h)

lemma both (l : Meets h false (max 2102 (leftM h)) (rightM h))
    (r : Meets h true (max 2102 (leftM h)) (rightM h)) : Whole h := by
  intro p
  cases p
  · exact l
  exact r

lemma all_of_whole (s : Sizing n m q h X) (D : Base n m q h X long)
    (u : h<400) (w : Whole h) (e : ↥(lev n m) ≃ ↥(lev n (m+1)))
    (cp : ∀ z,z.val ⊆ (e z).val) : Nonempty (Inner.CentralPartition e) := by
  obtain ⟨c,d⟩ := window s
  exact w long s D u (max_le (by have := s.odd;have := s.start;omega) c) d e cp

end Middle
end
end Furedi.Outer.Design
