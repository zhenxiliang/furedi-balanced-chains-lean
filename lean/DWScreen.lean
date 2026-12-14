import DWRegions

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

/-- A bin for demands, using a strict lower and an inclusive upper endpoint. -/
structure Bin where
  left : ℕ
  right : ℕ
  cap : ℕ

/-- All the tests used for one set of quantile margins. -/
structure Case where
  L : Atlas
  H : Atlas
  jump : ℕ
  lo : ℕ
  hi : ℕ
  bins : List Bin

namespace Case
variable (C : Case)
def fee (p x y i j : ℕ) := decide (10*x+i*p ≤ 10*y+j*p)
def safe (v : Bin) : Bool :=
  let e := v.cap+v.right+C.jump
  let bonus := if 2700≤v.left then C.lo else 0
  decide (4000≤v.cap ∧ v.cap≤10000 ∧ v.right≤4600 ∧ e≤15000) &&
  (inspect (fun _ x => decide (e ≤ x.a)) C.H.table ||
    fee C.L.parts (C.H.up (upTo e)) (C.L.down (prior v.left)) 1 bonus) &&
  (inspect (fun _ x => decide (x.d ≤ v.cap)) C.H.table ||
    fee C.L.parts (C.L.up (after v.right)) (C.H.down (kept v.cap)) C.hi 0)

def steps (t : Bin → Bool) : ℕ → List Bin → Bool
 | a,[] => decide (4600≤a)
 | a,x::xs => decide (x.left ≤ a) && t x && steps t x.right xs

def general : Bool :=
  decide (0<C.L.parts ∧ C.L.parts=C.H.parts) &&
  inspect (fun _ => trim) C.L.table && inspect (fun _ => island) C.H.table &&
  steps C.safe 0 C.bins

def covers (J : Frame) :=
  C.L.admitted J.rawL J.goalL (-J.au-unitError) (-J.al) &&
    C.H.admitted J.rawH J.goalH (J.bl-unitError) J.bu && C.general

lemma locate {P : Bin → Bool} {l : List Bin} (v : steps P a l)
    (lft : a*h<10000*d) (rgt : 10000*d≤4600*h) :
    ∃ x : Bin, P x ∧ x.left*h<10000*d ∧ 10000*d≤x.right*h := by
  induction l generalizing a with
  | nil =>
    have k : 4600≤a := of_decide_eq_true v
    exact (not_le.mpr lft (rgt.trans (Nat.mul_le_mul_right h k))).elim
  | cons x xs ih =>
    simp only [steps,Bool.and_eq_true,decide_eq_true_eq] at v
    rcases le_or_gt (10000*d) (x.right*h) with b|b
    · exact ⟨x,v.1.2,(Nat.mul_le_mul_right h v.1.1).trans_lt lft,b⟩
    exact ih v.2 b

lemma comparison {P x y v w i j N : ℕ} (p : 0<P) (e : fee P v w i j)
    (upper : x*10000≤N*v) (lower : N*w ≤ y*10000) :
    (x:ℝ)/P ≤ (y:ℝ)/P + (j/100000-(i:ℝ)/100000)*N := by
  have x₁ : (x:ℝ)*10000 ≤ (N:ℝ)*v := by exact_mod_cast upper
  have y₁ : (N:ℝ)*w ≤ (y:ℝ)*10000 := by exact_mod_cast lower
  have z : 10*(v:ℝ)+(i:ℝ)*P ≤ 10*(w:ℝ)+(j:ℝ)*P := by exact_mod_cast of_decide_eq_true e
  have h₁ := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg N)
  have p₁ : (0:ℝ)<P := by exact_mod_cast p
  rw [←sub_le_iff_le_add',←sub_div,div_le_iff₀ p₁]
  linarith only [h₁,x₁,y₁]

structure Screen (C : Case) (h : ℕ) : Prop where
  high : 400≤h
  height : 80000 ≤ C.jump*h
  core : C.general

namespace Screen
variable {C : Case} (R : C.Screen h)
include R
lemma matching : 0<C.L.parts ∧ C.L.parts=C.H.parts := by
  have k := R.core
  simp only [general,Bool.and_eq_true,decide_eq_true_eq] at k
  exact k.1.1.1

lemma low : inspect (fun _ => trim) C.L.table := by
  have k := R.core
  simp only [general,Bool.and_eq_true] at k
  exact k.1.1.2

lemma high_ok : inspect (fun _ => island) C.H.table := by
  have k := R.core
  simp only [general,Bool.and_eq_true] at k
  exact k.1.2

lemma good : steps C.safe 0 C.bins := (Bool.and_eq_true _ _ |>.mp R.core).2

end Screen
end Case
end Chart

end
end Furedi.Outer.Design
