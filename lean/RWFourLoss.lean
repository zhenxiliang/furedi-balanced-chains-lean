import RWFourPay
import RWHighGrid

/-!
# Error allowances when the high reserve is used from height 400

Use the looser displacement 1/100000 and a variable interval for the
supplement volume. The bound charges both the exceptional strips and the
removed supplies. It leaves the high-dimension constants available as a
separate, sharper interface.
-/
namespace Furedi.Outer.Design
open Finset Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {n m q h X d i j : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {lo hi : ℝ}

structure MidExtras (A : Book n m q h long M U) (lo hi : ℝ) : Prop where
  cap : ∀ d, 27*h < 100*d → A.additions d = 0
  lower : lo * (W n*h : ℝ) ≤ A.extraVolume
  upper : (A.extraVolume:ℝ) ≤ hi * (W n*h : ℝ)

namespace Reserve

lemma total_loss400 (hh : 400 ≤ h) (A : Book n m q h long M U) :
    (high h).specialTotal A + (high h).pickVolume A ≤ 4*h^3*copies n := by
  have G := high_sized400 hh
  have ho : (high h).specialTotal A ≤ (high h).lengths.card * (2*h*copies n*(2*h)) := by
    rw [← Nat.cast_id (high h).lengths.card,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro d hd
    exact Nat.mul_le_mul (((high h).rare_bound A d).trans
      (Nat.mul_le_mul_right _ (G.cycle d hd))) ((Nat.sub_le _ _).trans G.special)
  have hc : 2*(high h).lengths.card ≤ h := by have := high_count h; omega
  have ht := Nat.mul_le_mul_right (2*h*copies n*(2*h)) hc
  nlinarith only [G.pick_volume A,ho,ht]

end Reserve

namespace Sizing
variable (s : Sizing n m q h X) (hh : 400 ≤ h)
include s hh

lemma copies_error400 : 100000*(4*h^2*copies n) < W n := by
  have v := Nat.mul_le_mul_right (h^2*copies n) (Nat.pow_le_pow_left hh 2)
  nlinarith only [v,s.copies_scale400,Nat.zero_le (h^2*copies n)]

lemma reservedCount400 (ht : i ≤ 4*h^2*copies n) : (i:ℝ)/W n < 1/100000 := by
  have he := (Nat.mul_le_mul_left 100000 ht).trans_lt (s.copies_error400 hh)
  have hw : 0 < (W n:ℝ) := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  rw [div_lt_iff₀ hw]
  have hx : 100000*(i:ℝ) < W n := by exact_mod_cast he
  linarith only [hx]

lemma loss400 (A : Book n m q h long M U) :
    ((Reserve.high h).specialTotal A:ℝ) + (Reserve.high h).pickVolume A <
      ((W n:ℝ)*h)/100000 := by
  have he := Nat.mul_lt_mul_of_pos_right (s.copies_error400 hh) (show 0 < h by omega)
  have hl : 100000*((Reserve.high h).specialTotal A+(Reserve.high h).pickVolume A) < W n*h := by
    apply lt_of_le_of_lt _ he
    exact (Nat.mul_le_mul_left 100000 (Reserve.total_loss400 hh A)).trans_eq (by ring)
  rw [← Nat.cast_add,lt_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast hl

end Sizing

namespace MidExtras
variable (E : MidExtras A lo hi)
include E

lemma fits (d : ℕ) (hd : (Reserve.high h).d₁ < d) : A.additions d = 0 := by
  apply E.cap
  simp only [Reserve.high] at hd
  omega

lemma left (s : Sizing n m q h X) (hh : 400 ≤ h) (a : ℕ) :
    ((if 27*h < 100*a then lo else 0) - 1/100000) * (W n*h : ℝ) ≤
      ((Reserve.high h).supplements A a:ℝ) - (Reserve.high h).specialTotal A := by
  have hp := s.loss400 hh A
  split
  next he =>
    have e := (Reserve.high h).fullPrefix_le A a
    rw [(Reserve.high h).fullPrefix_total A a E.fits
      (fun d hd => E.cap d (by omega))] at e
    have ee : (A.extraVolume:ℝ) ≤ ((Reserve.high h).supplements A a:ℝ) +
        (Reserve.high h).pickVolume A := by exact_mod_cast e
    linarith only [ee,E.lower,hp]
  linarith only [Nat.cast_nonneg (α:=ℝ) ((Reserve.high h).supplements A a),
    Nat.cast_nonneg (α:=ℝ) ((Reserve.high h).pickVolume A),hp]

lemma right (b : ℕ) :
    ((Reserve.high h).supplements A (b+1):ℝ) ≤ hi * (W n*h : ℝ) := by
  have he := ((Reserve.high h).supplements_le A (b+1)).trans
    ((Reserve.high h).fullPrefix_upper A (b+1) E.fits)
  exact (Nat.cast_le.mpr he).trans E.upper

end MidExtras
end
end Furedi.Outer.Design
