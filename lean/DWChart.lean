import DWPrism
import RWEnds
import RWQuantile
import HGHighTurns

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

/-- Grid coordinate t stands for the prefix through floor(t*h/10000).
Coordinate zero is the empty prefix. Coordinate 30001 is the tail. -/
def cut (h q t : ℕ) := if t=0 then 0 else
  if 30000<t then q+2 else t*h/10000+1

def readBox (h q : ℕ) (A : Box) : Box :=
  ⟨cut h q A.a,cut h q A.b-1,cut h q A.c,cut h q A.d-1⟩

lemma cut_zero (h q : ℕ) : cut h q 0 = 0 := if_pos rfl
lemma cut_pos (h q : ℕ) (ht : 0<t) : 1 ≤ cut h q t := by
  rw [cut,if_neg ht.ne']
  split <;> omega

lemma cut_fixed (h q : ℕ) (ht : 0<t) (hi : t≤30000) :
    cut h q t = t*h/10000+1 := by rw [cut,if_neg ht.ne',if_neg (by omega)]

lemma left (h q : ℕ) (hi : t≤30000) : t*h ≤ cut h q t*10000 := by
  by_cases a : t=0
  · subst t;simp
  rw [cut_fixed _ _ (by omega) hi];omega

lemma right (h q : ℕ) (hi : t≤30000) : (cut h q t-1)*10000 ≤ t*h := by
  by_cases a : t=0
  · subst t;simp [cut]
  rw [cut_fixed _ _ (by omega) hi];omega

lemma brackets (hh : 10000≤h) (ht : 0<t) :
    (t-1)*h≤10000*(t*h/10000) ∧ 10000*(t*h/10000)≤t*h ∧ 0<t*h/10000 := by
  rw [Nat.sub_mul]
  have x := Nat.mul_le_mul_right h ht
  omega

/-- Lower and upper envelopes at query coordinates. The two additional
tests certify exact saturation at zero and at the final population. -/
structure Curve where
  below : ℕ → ℤ
  above : ℕ → ℤ
  zeroAt : ℕ → Bool
  fullAt : ℕ → Bool
  valid : ℕ → Bool

structure Sound (C : Curve) (n h q : ℕ) (f : ℕ → ℕ) (k : ℕ) : Prop where
  zero : ∀ t,C.zeroAt t → before f (cut h q t)=0
  full : ∀ t,C.fullAt t → before f (cut h q t)=before f k
  span : ∀ t,C.valid t →
    signed (C.below t) ≤ (before f (cut h q t):ℝ)/W n ∧
    (before f (cut h q t):ℝ)/W n ≤ signed (C.above t)

def blocked (P : ℕ) (x : ℤ) (e : ℕ) : Bool := decide (x*P ≤ (e:ℤ)*Round.scale)
def passed (P : ℕ) (x : ℤ) (e : ℕ) : Bool := decide ((e:ℤ)*Round.scale ≤ x*P)

def accepts (C : Curve) (P e x y : ℕ) :=
  decide (0<y) &&
  (C.zeroAt x || (C.valid x && blocked P (C.above x) e)) &&
  (C.fullAt y || (C.valid y && passed P (C.below y) (e+1)))

lemma bnd {v : ℕ} {x : ℤ} (b : blocked P x e)
    (z : (v:ℝ)/W n ≤ signed x) : v*P≤e*W n := by
  have d := of_decide_eq_true b
  have h : (x:ℝ)*P ≤ e*(10:ℝ)^18 := by
    unfold Round.scale at d
    exact_mod_cast d
  have c : (v:ℝ) / W n * P ≤ e := by
    apply (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg P)).trans
    rw [signed,div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
    exact h
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr (width_pos n))] at c
  exact_mod_cast c

lemma pay {v : ℕ} {x : ℤ} (b : passed P x e)
    (z : signed x ≤ (v:ℝ)/W n) : e*W n≤v*P := by
  have d := of_decide_eq_true b
  have h : (e:ℝ)*(10:ℝ)^18 ≤ (x:ℝ)*P := by
    unfold Round.scale at d
    exact_mod_cast d
  have c : (e:ℝ) ≤ (v:ℝ) / W n * P := by
    apply le_trans _ (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg P))
    rw [signed,div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    exact h
  rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr (width_pos n))] at c
  exact_mod_cast c

lemma Sound.ok {C : Curve} (w : Sound C n h q f k) (yes : accepts C P e a b) :
    before f (cut h q a)*P≤e*W n ∧
    min ((e+1)*W n) (before f k*P) ≤ before f (cut h q b-1+1)*P := by
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨p,l⟩,u⟩ := yes
  rw [Nat.sub_add_cancel (cut_pos _ _ p)]
  constructor
  · rcases l with z|⟨i,v⟩
    · rw [w.zero _ z,zero_mul];exact Nat.zero_le _
    exact bnd v (w.span _ i).2
  rcases u with z|⟨i,v⟩
  · rw [w.full _ z];exact min_le_right _ _
  exact (min_le_left _ _).trans (pay v (w.span _ i).1)

end Chart

end
end Furedi.Outer.Design
