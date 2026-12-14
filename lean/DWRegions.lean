import DWArea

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

def bottom (h i : ℕ) := i*h/10000+1
def limit (h j : ℕ) := j*h/10000
def prior (a : ℕ) (B : Box) := if B.lowMax ≤ a then B.lowMin else 0
def after (b : ℕ) (B : Box) := if B.lowMin ≤ b then B.lowMax else 0
def upTo (u : ℕ) (B : Box) := if B.a<u then B.highMax else 0
def kept (v : ℕ) (B : Box) := if B.d≤v then B.highMin else 0
def island (B : Box) := deep B && decide (B.b≤30000 ∨ 15000≤B.a)

lemma bridge_min (B : Box) (v : trim B) (a : ℕ) :
    h*prior a B ≤ (if (readBox h q B).lowMax < bottom h a then
        (readBox h q B).lowMin else 0) * 10000 := by
  simp only [trim,regular,validBox,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨x,y,z⟩,w⟩,_⟩ := v
  have s : (readBox h q B).lowMax*10000 ≤ h*B.lowMax := max_gap z x
  unfold prior
  split
  · next g =>
    have b := s.trans (Nat.mul_le_mul_left h g)
    rw [mul_comm h a] at b
    rw [if_pos (by unfold bottom;omega)]
    exact min_gap w y
  rw [mul_zero];exact Nat.zero_le _

lemma bridge_max (B : Box) (v : trim B) (b : ℕ) (hp : 0<h) :
    (if (readBox h q B).lowMin ≤ limit h b then (readBox h q B).lowMax else 0)*10000 ≤
      h*after b B := by
  simp only [trim,regular,validBox,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨x,y,z⟩,w⟩,_⟩ := v
  have s : h*B.lowMin ≤ (readBox h q B).lowMin*10000 := min_gap w y
  split
  · next g =>
    have t : h*B.lowMin ≤ h*b := by rw [mul_comm h b];unfold limit at g;omega
    rw [after,if_pos (Nat.le_of_mul_le_mul_left t hp)]
    exact max_gap z x
  rw [zero_mul];exact Nat.zero_le _

lemma bridge_high (B : Box) (v : island B) (k b r : ℕ)
    (margin : 80000≤r*h) (small : k+b+r≤15000) :
    (if (readBox h q B).a < limit h k+limit h b+8 then (readBox h q B).highMax else 0)*
       10000 ≤ h*upTo (k+b+r) B := by
  simp only [island,deep,validBox,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨x,y,z⟩,_⟩,w⟩ := v
  split
  · next g =>
    have e : B.a < k+b+r := by
      by_contra! j
      have a := (Nat.mul_le_mul_right h j).trans (left h q x)
      rw [add_mul,add_mul] at a
      simp only [readBox,limit] at g
      omega
    rw [upTo,if_pos e]
    exact max_gap (by omega : B.b≤30000) y
  rw [zero_mul];exact Nat.zero_le _

lemma bridge_kept (B : Box) (v : island B) (k : ℕ) :
    h*kept k B ≤ (if (readBox h q B).d ≤ limit h k then (readBox h q B).highMin else 0)*
       10000 := by
  simp only [island,deep,validBox,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨x,y,z⟩,_⟩,_⟩ := v
  unfold kept
  split
  · next r =>
    have a := (right h q z).trans (Nat.mul_le_mul_right h r)
    rw [if_pos (by simp only [readBox,limit];omega)]
    exact min_gap z x
  rw [mul_zero];exact Nat.zero_le _

end Chart

end
end Furedi.Outer.Design
