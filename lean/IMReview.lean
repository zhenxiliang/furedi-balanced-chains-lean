import IMCounts
import RWFastAdjust

/-!
# Computable guards on a leaf of parameter space

If both adjacent signs are not determined by the intervals, bound the
difference directly. The 4 units in these integer tests cover both
endpoints' apportionment errors. The adjustment table is a parameter,
to allow several equivalent realizations of the range sums.
-/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}

def every (N : ℕ) (f : ℕ → Bool) := (List.range N).all f

lemma every_iff {N : ℕ} {f : ℕ → Bool} : every N f ↔ ∀ j<N, f j := by
  simp [every,List.all_eq_true]

namespace Model
variable (A : Model h long)

def upAt (i t : ℕ) : Bool :=
  decide ((A.rods (i+1)).hi + ((A.kind t).hi - (A.kind (t+1)).lo) + 4 ≤ (A.rods i).lo)

def downAt (i t : ℕ) : Bool :=
  decide ((A.rods i).hi + (A.chosen (t+1)).hi + 4 ≤
    (A.rods (i+1)).lo + (A.chosen t).lo)

def rising (i : ℕ) : Bool :=
  decide (i < 2) || decide ((A.target i).hi ≤ (A.rods i).lo) ||
    decide ((A.rods (i+1)).hi < (A.target (i+1)).lo) ||
    (A.upAt i (i-1) && A.upAt i (i-2*long.toNat))

def falling (i : ℕ) : Bool :=
  decide (i < h/2) || decide ((A.rods i).hi < (A.target i).lo) ||
    decide ((A.target (i+1)).hi ≤ (A.rods (i+1)).lo) ||
    (A.downAt i (i-1) && A.downAt i (i-2*long.toNat))

def signs : Bool :=
  decide ((A.rods (h/2)).hi < (A.target (h/2)).lo) &&
    every (h/2) A.rising && every (h+1) A.falling

def payAt (v : ℕ → Adjust) (i : ℕ) : Bool :=
  let u := v i
  decide (u.adjLow.hi + u.adjHigh.hi ≤ (A.rods i).lo - (A.target i).hi) &&
  decide (u.adjPos.hi ≤ (A.target i).lo - (A.rods i).hi)

def pays (v : ℕ → Adjust) := every (3*h+1) (A.payAt v)

def fitAt (t : ℕ) : Bool :=
  let d := (Reserve.middle h).d₁
  (decide (t+long.toNat ≤ d) || (A.fixed t).hi == 0) &&
  (decide (2*t+1 ≤ d) || (A.taken t).hi == 0)

def fits := every h A.fitAt

def reviewWith (v : ℕ → Adjust) : Bool := A.signs && A.pays v && A.fits

end Model

def review (h : ℕ) (long : Bool) (L U : ℕ) (R D : ℕ → Band) (p : Band) : Bool :=
  decide (1 ≤ L) &&
    (Model.mk (h:=h) (long:=long) R D p).reviewWith (fastAdjust h (2*L-1) (2*U-1))

lemma Band.Holds.advance {I J : Band} {x y : ℕ} (a : I.Holds n x) (b : J.Holds n y)
    (h : I.hi + 4 ≤ J.lo) (hw : S ≤ W n) : x + 4 ≤ y := by
  apply Nat.le_of_mul_le_mul_right _ scale_pos
  rw [add_mul]
  apply le_trans _ b.1
  exact (Nat.add_le_add a.2 (Nat.mul_le_mul_left 4 hw)).trans
    (by rw [← add_mul];exact Nat.mul_le_mul_right _ h)

namespace Context
variable {A : Model h long} (E : Context n m q h X L U long A)
include E

lemma up_check (hu : i < h/2) (ht : t ≤ i) (e : A.upAt i t) :
    4 ≤ min 0 (typeChange n q t) + ((Design.rods n q i:ℝ) - Design.rods n q (i+1)) := by
  have z := E.tall
  have c := ((E.rods (i:=i+1) (by omega)).add
    ((E.kind (t:=t) (by omega)).sub (E.kind (t:=t+1) (by omega)))).advance
      (E.rods (i:=i) (by omega)) (of_decide_eq_true e) E.room
  have l : (Design.rods n q (i+1):ℝ) + 4 ≤ Design.rods n q i := by
    exact_mod_cast (by omega : Design.rods n q (i+1)+4 ≤ Design.rods n q i)
  have r : (Design.rods n q (i+1):ℝ)+posType n q t + 4 ≤
      (Design.rods n q i:ℝ)+posType n q (t+1) := by
    exact_mod_cast (by omega : Design.rods n q (i+1)+posType n q t+4 ≤
      Design.rods n q i+posType n q (t+1))
  rw [min_def,typeChange]
  split <;> linarith only [l,r]

lemma down_check (hu : i ≤ h) (e : A.downAt i t) :
    pickChange n q h t + ((Design.rods n q i:ℝ) - Design.rods n q (i+1)) ≤ -4 := by
  have z := E.tall
  have c := ((E.rods (i:=i) (by omega)).add (E.chosen (t+1))).advance
    ((E.rods (i:=i+1) (by omega)).add (E.chosen t)) (of_decide_eq_true e) E.room
  have e : (Design.rods n q i:ℝ) + picked n q h (t+1) + 4 ≤
      (Design.rods n q (i+1):ℝ) + picked n q h t := by exact_mod_cast c
  rw [pickChange]
  linarith only [e]

lemma signs (e : A.signs) : SignTest E.base.book := by
  have z := E.tall
  simp only [Model.signs,Bool.and_eq_true,decide_eq_true_eq,every_iff] at e
  obtain ⟨⟨e,a⟩,b⟩ := e
  refine ⟨(E.rods (by omega)).firm (E.target _) e,?_,?_⟩
  · intro i hi hu k
    have f := a i hu
    simp only [Model.rising,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at f
    rcases f with ((f|f)|f)|⟨f,g⟩
    · omega
    · exact (not_le_of_gt k ((E.target _).compare (E.rods (by omega)) f)).elim
    · exact (E.rods (by omega)).firm (E.target _) f
    have t := E.base.strict_rise hi hu
      (E.up_check hu (Nat.sub_le _ _) f) (E.up_check hu (Nat.sub_le _ _) g)
    omega
  intro i hi hu k
  have f := b i (Nat.lt_succ_of_le hu)
  simp only [Model.falling,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at f
  rcases f with ((f|f)|f)|⟨f,g⟩
  · omega
  · exact (not_le_of_gt ((E.rods (by omega)).firm (E.target _) f) k).elim
  · exact (E.target _).compare (E.rods (by omega)) f
  have t := E.base.strict_fall (by omega : 2 ≤ i) (E.down_check hu f) (E.down_check hu g)
  omega

end Context

end Furedi.Outer.Design.Middle
