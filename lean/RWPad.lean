import RWBand
import RWAllowance

/-!
# Interval bounds for the common reserve multiplicity

The only extra unit in the upper endpoint accounts for rounding
2W/n² up to an integer before multiplying by the coefficient.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 900000

variable {n h nlo nhi c d k : ℕ}

/-- nlo and nhi are bounds on the dimension, not on m+1. -/
structure Domain (n h nlo nhi : ℕ) : Prop where
  start : 3000 ≤ n
  height : 40 ≤ h
  top : h < 10000
  pos : 0 < nlo
  low : nlo ≤ n
  high : n ≤ nhi

def pad (nlo nhi c : ℕ) : Band :=
  if c = 0 then 0 else ⟨2*c*S / nhi^2, roundUp (2*c*S) (nlo^2) + 1⟩

/-- A computable sum indexed from one through k. -/
def positiveSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => positiveSum f k + f (k+1)

lemma positiveSum_eq (f : ℕ → ℕ) (k : ℕ) :
    positiveSum f k = ∑ d ∈ Icc 1 k, f d := by
  have he : positiveSum f k = ∑ i ∈ range k, f (1+i) := by
    induction k with
    | zero => simp [positiveSum]
    | succ k ih => rw [positiveSum,ih,sum_range_succ,Nat.add_comm 1]
  rw [he,← Nat.Ico_succ_right,sum_Ico_eq_sum_range,show k.succ-1 = k by omega]

def spec (h : ℕ) := positiveSum (Reserve.middle h).C ((Reserve.middle h).d₀-1)
def rc (h : ℕ) :=
  positiveSum (fun d => (Reserve.middle h).C d*d) ((Reserve.middle h).d₀-1)

namespace Domain
variable (D : Domain n h nlo nhi)
include D

lemma pad_lower (c : ℕ) : 2*c*S / nhi^2 * W n ≤ c * copies n * S := by
  have hn : 0 < n := by have := D.start; omega
  have hh : 0 < nhi := hn.trans_le D.high
  have he := Nat.div_mul_le_self (2*c*S) (nhi^2)
  have hc := (copies_enough hn).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left D.high 2))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hh 2)
  calc
    _ = (2*c*S / nhi^2 * nhi^2) * W n := by ring
    _ ≤ 2*c*S*W n := Nat.mul_le_mul_right _ he
    _ = c*S*(2*W n) := by ring
    _ ≤ c*S*(copies n*nhi^2) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

lemma pad_upper (hc : c ≤ h^3) : c * copies n * S ≤
    (roundUp (2*c*S) (nlo^2) + 1) * W n := by
  have hn : 0 < n := by have := D.start; omega
  have h₁ : c*S ≤ W n := by
    rw [Nat.mul_comm]
    exact (interval_pad D.start D.top hc).le
  have h₂ : copies n*n^2 ≤ 2*W n+n^2 := (roundUp_bounds _ (pow_pos hn 2)).2.le
  have h₃ := (roundUp_bounds (2*c*S) (pow_pos D.pos 2)).1.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left D.low 2))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 2)
  calc
    _ = c*S*(copies n*n^2) := by ring
    _ ≤ c*S*(2*W n+n^2) := Nat.mul_le_mul_left _ h₂
    _ = 2*c*S*W n + c*S*n^2 := by ring
    _ ≤ roundUp (2*c*S) (nlo^2)*n^2*W n + W n*n^2 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h₃) (Nat.mul_le_mul_right _ h₁)
    _ = _ := by ring

lemma pad_holds (hc : c ≤ h^3) : (pad nlo nhi c).Holds n (c*copies n) := by
  by_cases he : c = 0
  · rw [he,zero_mul,pad,if_pos rfl]
    exact Band.zero _
  rw [pad,if_neg he]
  exact ⟨D.pad_lower c,D.pad_upper hc⟩

lemma cycle_bound (hd : d ∈ (Reserve.middle h).lengths) :
    d ≤ h ∧ 0 < d ∧ (Reserve.middle h).C d ≤ 2*h := by
  have G := Reserve.middle_sized D.height
  exact ⟨G.length_le hd,(mem_Icc.mp hd).1,G.cycle d hd⟩

omit D in
lemma small_count (h : ℕ) : 10*((Reserve.middle h).d₀-1) ≤ h := by
  have := roundUp_bounds (9*h) (by decide : 0<100)
  simp only [Reserve.middle]
  omega

lemma rare_le (hd : d ∈ Icc 1 ((Reserve.middle h).d₀-1)) :
    d ∈ (Reserve.middle h).lengths := by
  have := D.height
  have := small_count h
  simp only [Reserve.middle,Reserve.lengths,mem_Icc] at *
  omega

lemma spec_rc : spec h ≤ rc h ∧ rc h ≤ h^3 := by
  rw [spec,rc,positiveSum_eq,positiveSum_eq]
  constructor
  · apply sum_le_sum
    intro d hd
    exact Nat.le_mul_of_pos_right _ (mem_Icc.mp hd).1
  let r := (Reserve.middle h).d₀-1
  have he : 10*r ≤ h := small_count h
  have h₁ : ∑ d ∈ Icc 1 r, (Reserve.middle h).C d*d ≤ r*(2*h*h) := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 r, 2*h*h := by
        apply sum_le_sum
        intro d hd
        have hh := D.cycle_bound (D.rare_le hd)
        exact Nat.mul_le_mul hh.2.2 hh.1
      _ = _ := by simp
  have hb : 2*r ≤ h := by omega
  exact h₁.trans (by nlinarith only [Nat.mul_le_mul_right (h*h) hb])

lemma pad_spec : (pad nlo nhi (spec h)).Holds n (spec h*copies n) :=
  D.pad_holds (D.spec_rc.1.trans D.spec_rc.2)

lemma pad_rc : (pad nlo nhi (rc h)).Holds n (rc h*copies n) :=
  D.pad_holds D.spec_rc.2

lemma cycle_cube : 2*h ≤ h^3 := by
  have := D.height
  have he : 2 ≤ h^2 := by nlinarith
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ he

lemma pad_c (hd : d ∈ (Reserve.middle h).lengths) :
    (pad nlo nhi ((Reserve.middle h).C d)).Holds n ((Reserve.middle h).C d * copies n) :=
  D.pad_holds ((D.cycle_bound hd).2.2.trans D.cycle_cube)

lemma pad_d (hd : d ∈ (Reserve.middle h).lengths) :
    (pad nlo nhi d).Holds n (d * copies n) :=
  D.pad_holds ((D.cycle_bound hd).1.trans ((by omega : h ≤ 2*h).trans D.cycle_cube))

end Domain
end Furedi.Outer.Design.Middle
