import DWRound

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

variable {a b : ℕ}
namespace Round

def rlo (u : ℕ) := lower (785399*u*(u+1)) (10^14)
def rhi (l : ℕ) := upper (785240*l*l) (10^14)
def glo (l u : ℕ) := 157048*l*rlo u/10^9
def ghi (l u : ℕ) := 157131*u*rhi l/10^9 + 1

def dLoPos (u : ℕ) := 1570*rlo u/1000
def dLoNeg (l u : ℕ) := 2468*u*(u+1)*rhi l/10^11+1
def dHiPos (l : ℕ) := 1571*rhi l/1000+1
def dHiNeg (l u : ℕ) := 2466*l*l*rlo u/10^11
def dlo (l u : ℕ) : ℤ := (dLoPos u:ℤ) - dLoNeg l u
def dhi (l u : ℕ) : ℤ := (dHiPos l:ℤ) - dHiNeg l u
def signed (i : ℤ) := (i:ℝ) / (10^18:ℝ)

lemma roundDown (a : ℕ) (_h : 0<b) : real (a/b) ≤ real a / b := by
  unfold real
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right Nat.cast_div_le sp.le

lemma roundUp (a : ℕ) (h : 0<b) : real a / b ≤ real (a/b+1) := by
  unfold real
  rw [div_right_comm,div_le_div_iff_of_pos_right sp,div_le_iff₀ (Nat.cast_pos.mpr h)]
  exact_mod_cast ((Nat.lt_mul_div_succ a h).le.trans_eq (Nat.mul_comm _ _))

lemma mul_real (a b : ℕ) : real (a*b) = a * real b := by
  unfold real;rw [Nat.cast_mul,mul_div_assoc]

lemma sub_real (a b : ℕ) : signed ((a:ℤ)-b) = real a - real b := by
  simp only [signed,real,scale,Int.cast_sub,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,sub_div]

lemma gap_round (a b : ℕ) :
    real (glo a b) ≤ 157048/10^5 * (a/10000:ℝ) * real (rlo b) ∧
    157131/10^5 * (b/10000:ℝ) * real (rhi a) ≤ real (ghi a b) := by
  unfold glo ghi
  constructor
  · refine (roundDown _ (by decide)).trans_eq ?_
    rw [mul_real];push_cast;ring
  refine le_trans (le_of_eq ?_) (roundUp _ (by decide))
  rw [mul_real];push_cast;ring

lemma change_round (a b : ℕ) :
    signed (dlo a b) ≤ 1570/1000 * real (rlo b) -
      2468/1000 * (b/10000:ℝ) * (((b:ℝ)+1)/10000) * real (rhi a) ∧
    1571/1000 * real (rhi a) - 2466/1000 * (a/10000:ℝ) * (a/10000:ℝ) * real (rlo b) ≤
      signed (dhi a b) := by
  rw [dlo,dhi,sub_real,sub_real]
  unfold dLoPos dLoNeg dHiPos dHiNeg
  constructor
  · refine sub_le_sub ((roundDown _ (by decide)).trans_eq ?_)
      (le_trans (le_of_eq ?_) (roundUp _ (by decide)))
    all_goals rw [mul_real];push_cast;ring
  refine sub_le_sub (le_trans (le_of_eq ?_) (roundUp _ (by decide)))
    ((roundDown _ (by decide)).trans_eq ?_)
  all_goals rw [mul_real];push_cast;ring

end Round

def layerGap (n m i : ℕ) := n.choose (m+1-i) - n.choose (m-i)

end
end Furedi.Outer.Design
