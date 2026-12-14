import RWCostScale

/-!
# Integer reserve parameters

Both high ranges can use the same multiplicity ceil(2W/n²). For
height at least 10000 the larger reserve still costs less than
4·10⁻⁸ of the width after multiplication by 10h², and even the
smallest stock margin 0.001W/h exceeds that cost.
-/
namespace Furedi.Outer.Rewire
open Finset ExactFlow
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {a c d h n : ℕ}

def roundUp (a d : ℕ) := (a + (d-1))/d

lemma roundUp_bounds (a : ℕ) (hd : 0 < d) :
    a ≤ roundUp a d * d ∧ roundUp a d * d < a+d := by
  have he := Nat.div_add_mod (a+(d-1)) d
  have hm := Nat.mod_lt (a+(d-1)) hd
  unfold roundUp
  rw [Nat.mul_comm]
  omega

/-- Smallest integer at least a and congruent to one modulo d.
For d = 1 the congruence is vacuous. -/
def cycleLength (a d : ℕ) := roundUp (a-1) d * d + 1

lemma cycle_bounds (ha : 0 < a) (hd : 0 < d) :
    a ≤ cycleLength a d ∧ cycleLength a d < a+d ∧ cycleLength a d % d = 1 % d := by
  have := roundUp_bounds (a-1) hd
  unfold cycleLength
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]

lemma cycle_scale {p k : ℕ} (hp : 0 < p) (hk : 0 < k) (hd : 0 < d) :
    p ≤ cycleLength (roundUp p k) d * k ∧
    cycleLength (roundUp p k) d * k < p+d*k := by
  obtain ⟨hl,hu⟩ := roundUp_bounds p hk
  have ht : 0 < roundUp p k := Nat.pos_of_mul_pos_right (hp.trans_le hl)
  obtain ⟨hx,hy,_⟩ := cycle_bounds ht hd
  refine ⟨hl.trans (Nat.mul_le_mul_right _ hx),?_⟩
  have hb := Nat.mul_le_mul_right k hy
  rw [Nat.succ_mul,Nat.add_mul] at hb
  omega

lemma large_cycle (hh : 10000 ≤ h) (hd : 0 < d) (he : 100*d ≤ 46*h) :
    let c := cycleLength (roundUp (13*h) 10) d
    d ≤ c ∧ c < 2*h ∧ c % d = 1 % d ∧
      15*h ≤ 10*(h/4+c) ∧ 10*(h/4+c) ≤ 21*h := by
  dsimp
  have h₁ := cycle_scale (p := 13*h) (k := 10) (by omega) (by omega) hd
  have h₂ := roundUp_bounds (13*h) (show 0 < 10 by omega)
  have h₃ := (cycle_bounds (show 0 < roundUp (13*h) 10 by omega) hd).2.2
  omega

lemma middle_cycle (hh : 40 ≤ h) (hd : 0 < d) (he : 100*d ≤ 46*h) :
    let c := cycleLength (roundUp (6*h) 5) d
    d ≤ c ∧ 100*c < 166*h ∧ c % d = 1 % d := by
  dsimp
  have h₁ := cycle_scale (p := 6*h) (k := 5) (by omega) (by omega) hd
  have h₂ := roundUp_bounds (6*h) (show 0 < 5 by omega)
  have h₃ := (cycle_bounds (show 0 < roundUp (6*h) 5 by omega) hd).2.2
  omega

def copies (n : ℕ) := roundUp (2*W n) (n^2)

lemma copies_enough (hn : 0 < n) : 2*W n ≤ copies n*n^2 :=
  (roundUp_bounds _ (pow_pos hn 2)).1

lemma width_quadratic (hn : 30 ≤ n) : 4*n^2 ≤ W n := by
  have he : (n:ℝ)^2 ≤ (1/4 : ℝ) * n.choose 3 := by
    apply choose_scaled hn (by norm_num) (by norm_num)
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  have h : 4*(n:ℝ)^2 ≤ n.choose 3 := by linarith only [he]
  exact (show 4*n^2 ≤ n.choose 3 by exact_mod_cast h).trans (Nat.choose_le_middle 3 n)

lemma copies_cost (hn : 30 ≤ n) : 4*n^2*copies n < 9*W n := by
  have he := (roundUp_bounds (2*W n) (pow_pos (show 0 < n by omega) 2)).2
  have := width_quadratic hn
  unfold copies
  rw [mul_assoc,Nat.mul_comm (n^2)]
  omega

lemma copies_scale (hh : 10000 ≤ h) (hn : 5*h^2 ≤ 2*n) :
    25*h^4*copies n < 9*W n := by
  have h₂ : 10000^2 ≤ h^2 := Nat.pow_le_pow_left hh _
  have h₄ : 25*h^4 ≤ 4*n^2 := by
    have he := Nat.pow_le_pow_left hn 2
    rw [mul_pow,mul_pow,← pow_mul] at he
    exact he
  exact (Nat.mul_le_mul_right _ h₄).trans_lt (copies_cost (by omega))

lemma copies_error (hh : 10000 ≤ h) (hn : 5*h^2 ≤ 2*n) :
    25000000 * (10*h^2*copies n) < W n := by
  have he := copies_scale hh hn
  have a := Nat.mul_le_mul_right (h^2*copies n) (Nat.pow_le_pow_left hh 2)
  nlinarith only [a,he,Nat.zero_le (W n)]

lemma copies_capacity (hh : 10000 ≤ h) (hn : 5*h^2 ≤ 2*n) :
    1000*h*(10*h^2*copies n) < W n := by
  have he := copies_scale hh hn
  have a := Nat.mul_le_mul_right (h^3*copies n) hh
  nlinarith only [a,he,Nat.zero_le (W n)]

lemma interval_width (hn : 3000 ≤ n) : 10^25 < W n := by
  have he : (10:ℕ)^25 < (3000:ℕ).choose 9 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  exact he.trans_le ((Nat.choose_le_choose 9 hn).trans (Nat.choose_le_middle 9 n))

lemma interval_pad (hn : 3000 ≤ n) (hh : h < 10000) (hc : c ≤ h^3) :
    10^13*c < W n := by
  have hu := Nat.pow_le_pow_left (Nat.le_of_lt hh) 3
  have := interval_width hn
  omega

end Furedi.Outer.Rewire
