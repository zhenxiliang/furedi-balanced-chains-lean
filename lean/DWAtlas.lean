import DWCurves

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

/-- An array of ordered quantile boxes. All but the last partly
occupied boxes may be used to certify a lower bound on mass. -/
def atBox (l : List Box) (j : ℕ) : Box := (l[j]?).getD ⟨0,0,0,0⟩

def allAt {α : Type} (t : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | i, x::xs => t i x && allAt t (i+1) xs

lemma allAt_get {α : Type} {t : ℕ → α → Bool} {xs : List α} (y : α)
    (check : allAt t k xs) (hi : i<xs.length) : t (k+i) (xs[i]?.getD y) := by
  induction xs generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [allAt,Bool.and_eq_true] at check
    cases i with
    | zero => simpa using check.1
    | succ i =>
      have h := ih check.2 (show i<xs.length by simpa using hi)
      simpa only [show k+1+i=k+(i+1) by omega,List.getElem?_cons_succ] using h

def inspect (t : ℕ → Box → Bool) (xs : List Box) := allAt t 0 xs
lemma inspect_get {t : ℕ → Box → Bool} {xs : List Box} (check : inspect t xs)
    (hi : i<xs.length) : t i (atBox xs i) := by
  simpa only [atBox,zero_add] using allAt_get ⟨0,0,0,0⟩ check hi

structure Atlas where
  parts : ℕ
  whole : ℕ
  table : List Box

namespace Atlas
variable (T : Atlas)
def grid (n h q : ℕ) : Grid where
  N := T.table.length
  S := T.parts
  z k := k*W n
  box k := readBox h q (atBox T.table k)
  full k := decide (k<T.whole)

lemma width (n h q i : ℕ) : (T.grid n h q).width i = W n := by
  simp [Grid.width,grid,add_mul]

def flag (C E : Curve) (i : ℕ) (x : Box) :=
  accepts C T.parts i x.a x.b && accepts E T.parts i x.c x.d

def admitted (C E : Curve) (l u : ℤ) : Bool :=
  decide (0<T.parts) && blocked T.parts u T.table.length && passed T.parts l T.whole &&
    inspect (T.flag C E) T.table

theorem sound {C E : Curve} {l u : ℤ} {r j : ℕ}
    (check : T.admitted C E l u)
    (left : Sound C n h q f r) (right : Sound E n h q g j)
    (same : before f r = before g j)
    (pop : signed l ≤ (before f r:ℝ)/W n ∧ (before f r:ℝ)/W n ≤ signed u) :
    (T.grid n h q).Valid f g r j := by
  simp only [admitted,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨p,top⟩,bottom⟩,code⟩ := check
  refine ⟨same,p,zero_mul _,fun e _ => Nat.mul_le_mul_right _ (Nat.le_succ _),
    bnd top pop.2,?_,?_,?_⟩
  · intro i _ k
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (of_decide_eq_true k))).trans
      (pay bottom pop.1)
  · intro i hi _
    apply left.ok
    exact ((Bool.and_eq_true _ _).mp (inspect_get code hi)).1
  intro i hi _
  apply right.ok
  exact ((Bool.and_eq_true _ _).mp (inspect_get code hi)).2

end Atlas

end Chart
end
end Furedi.Outer.Design
