import IMBand

/-! Convex interpolation of two nonnegative counts. Choosing the
endpoint of the weight interval separately for each extremum keeps
the bound valid when the ordering of the two inputs is uncertain. -/
namespace Furedi.Outer.Design.Middle
open Finset BooleanExtensions Rewire ExactFlow
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m h q X L U t k i j a b : ℕ} {long : Bool} {R D : ℕ → Band} {p : Band}
namespace Band
variable {I J P : Band} {x y : ℕ} {r : ℝ}

def mixAt (z x y : ℕ) := z*x + (S-z)*y
def mixLow (P I J : Band) := if I.lo ≤ J.lo then P.hi else P.lo
def mixHigh (P I J : Band) := if I.hi ≤ J.hi then P.lo else P.hi

def mix (P I J : Band) : Band :=
  ⟨mixAt (mixLow P I J) I.lo J.lo / S, mixAt (mixHigh P I J) I.hi J.hi / S + 1⟩

lemma mix_cast (hp : k ≤ S) :
    (mixAt k x y:ℝ) = k*(x:ℝ)+((S:ℝ)-k)*y := by
  rw [mixAt,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp]

lemma Rate.mix_low (e : P.Rate r) (I J : Band) :
    ((P.mix I J).lo:ℝ) ≤ blend r I.lo J.lo := by
  obtain ⟨hr,hu,hp,hl,hh⟩ := e
  have lo : P.lo ≤ S := by
    exact_mod_cast hl.trans (mul_le_of_le_one_left scale_real.le hu)
  apply (Nat.cast_div_le (m:=mixAt (mixLow P I J) I.lo J.lo) (n:=S)).trans
  rw [div_le_iff₀ scale_real,blend,mixLow]
  split
  · rename_i h
    rw [mix_cast hp]
    have d := mul_nonneg (sub_nonneg.mpr hh)
      (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr h))
    linarith only [d]
  · rename_i h
    rw [mix_cast lo]
    have d := mul_nonneg (sub_nonneg.mpr hl)
      (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_ge h)))
    linarith only [d]

lemma Rate.mix_high (e : P.Rate r) (I J : Band) :
    blend r I.hi J.hi ≤ ((P.mix I J).hi:ℝ) := by
  obtain ⟨hr,hu,hp,hl,hh⟩ := e
  have lo : P.lo ≤ S := by
    exact_mod_cast hl.trans (mul_le_of_le_one_left scale_real.le hu)
  change _ ≤ ((mixAt (mixHigh P I J) I.hi J.hi / S + 1:ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_one]
  apply le_trans _ (lower_fraction _ _ scale_pos).2.le
  rw [le_div_iff₀ scale_real,blend,mixHigh]
  split
  · rename_i h
    rw [mix_cast lo]
    have d := mul_nonneg (sub_nonneg.mpr hl)
      (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr h))
    linarith only [d]
  · rename_i h
    rw [mix_cast hp]
    have d := mul_nonneg (sub_nonneg.mpr hh)
      (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_ge h)))
    linarith only [d]

lemma Rate.mix_real (e : P.Rate r) (a : I.Holds n x) (b : J.Holds n y) :
    (P.mix I J).Realizes n (blend r x y) := by
  have h := e.1
  have k := sub_nonneg.mpr e.2.1
  have wp := Nat.cast_nonneg (α:=ℝ) (W n)
  constructor
  · apply (mul_le_mul_of_nonneg_right (e.mix_low I J) wp).trans
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left a.real.1 h,mul_le_mul_of_nonneg_left b.real.1 k]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (e.mix_high I J) wp)
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left a.real.2 h,mul_le_mul_of_nonneg_left b.real.2 k]

end Band

end Furedi.Outer.Design.Middle
