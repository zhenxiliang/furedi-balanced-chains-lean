import PWeight

namespace Furedi.Outer.Design
open Finset BooleanExtensions ExactFlow Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option exponentiation.threshold 4096
variable {n m M q h X i j k r t : ℕ} {long : Bool} {x y z : ℝ}

namespace Panels
open Round Rewire
variable {a b l u r k B N : ℕ} {x y z : ℝ}


def coeff (n m h t : ℕ) :=
  max (-ratioAt n m (h+1)) (ratioAt n m (h-t)-1)
def phi (n m q h X : ℕ) (long : Bool) (i : ℕ) :=
  ratioAt n m (h+i) + blend (share n q X)
    (coeff n m h i) (coeff n m h (i+1-2*long.toNat))

def loss : ℤ := 10^11
lemma e_loss : signed loss = 1/10^7 := by norm_num [loss,signed]

lemma harmonic (D : Base n m q h X long) (_hi : 0 < i) (u : i≤q) :
    prefixMix n q h X long i / W n = phi n m q h X long i := by
  have c := D.params.cut
  unfold phi coeff prefixMix
  rw [←D.base_ratio,←D.base_ratio,ratioAt,layerSize,trailing,if_pos u,
    show m-(h+i)=q-i by omega,blend,blend]
  ring

lemma psi_tol (D : Base n m q h X long) (hh : 400≤h) (hi : 0 < i) (u : i≤q) :
    phi n m q h X long i - signed loss ≤ psiRatio n q h X long i ∧
    psiRatio n q h X long i ≤ phi n m q h X long i + signed loss := by
  have p : 10^7 ≤ W n := by have := D.mid_square_room hh;nlinarith
  have k : (10:ℝ)^7 ≤ W n := by exact_mod_cast p
  have b : 1/(W n:ℝ) ≤ signed loss := by
    rw [e_loss];exact one_div_le_one_div_of_le (by positivity) k
  have v := (abs_lt.mp (D.prefix_error hi))
  rw [psiRatio,←harmonic D hi u]
  constructor
  · apply le_trans (sub_le_sub le_rfl b)
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [v.1]) (Nat.cast_nonneg _)
  apply le_trans _ (add_le_add le_rfl b)
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [v.2]) (Nat.cast_nonneg _)

lemma mono_weight {x y a b : ℝ} (p : 0≤x) (q : x≤1) (l : a≤y) (u : b≤z) :
    blend x a b ≤ blend x y z := by
  exact add_le_add (mul_le_mul_of_nonneg_left l p)
    (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr q))

lemma change_weight {x y a b : ℝ} (e : a≤b) (h : x≤y) :
    blend y a b ≤ blend x a b := by
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]

lemma order (D : Base n m q h X long) (e : i≤j) :
    coeff n m h i ≤ coeff n m h j := by
  unfold coeff
  rw [←D.base_ratio,←D.base_ratio]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sub_le_sub (Nat.cast_le.mpr (D.before_mono e)) le_rfl

def pack (a : ℕ) (u v : ℤ) : ℤ := (u*a + v*((whole:ℤ)-a))/whole

lemma estimate (a : ℕ) (u v : ℤ) :
    signed (pack a u v) ≤ blend (val a) (signed u) (signed v) ∧
    blend (val a) (signed u) (signed v) ≤ signed (pack a u v+1) := by
  let z := u*a + v*((whole:ℤ)-a)
  have p : (0:ℤ)<whole := by norm_num [whole]
  have l : (whole:ℤ)*(z/whole) ≤ z := by
    rw [mul_comm];exact Int.ediv_mul_le _ p.ne'
  have d : z ≤ (whole:ℤ)*(z/whole+1) := by
    have e := Int.ediv_add_emod z (whole:ℤ)
    have t := Int.emod_lt_of_pos z p
    rw [mul_add,mul_one];omega
  have r := (Int.cast_le (R:=ℝ)).mpr l
  have s := (Int.cast_le (R:=ℝ)).mpr d
  change (↑((whole:ℤ)*pack a u v):ℝ) ≤ (z:ℝ) at r
  change (z:ℝ) ≤ (↑((whole:ℤ)*(pack a u v+1)):ℝ) at s
  have t : (z:ℝ) = (u:ℝ)*a + (v:ℝ)*((whole:ℝ)-a) := by unfold z;push_cast;rfl
  rw [t,Int.cast_mul,Int.cast_natCast] at r
  rw [t,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_one] at s
  unfold signed blend val
  unfold whole at r s
  norm_num only [Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat] at r s ⊢
  constructor <;> linarith only [r,s]

end Panels

end
end Furedi.Outer.Design
