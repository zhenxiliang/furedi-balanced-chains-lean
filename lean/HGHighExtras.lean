import HGHighSigns
import RWHighGrid

/-!
# Large-height supplemental volume, without quadrature

All remaining positive types lie below 0.1201 h and every positive
type through floor(0.1189 h) remains before the unit heads are paid.
Four rational cells suffice to bound the per-type gaps. The moment
is then an elementary arithmetic progression.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Round

namespace SignCells

private def midCell (a b : ℕ) :=
  decide (7*10^17 ≤ glo a b ∧ ghi a b ≤ 8*10^17)

lemma central_gap (l : 8799*h ≤ 10000*i) (u : 10000*i ≤ 10000*h) :
    ∃ a b, a*h ≤ 10000*i ∧ 10000*i ≤ b*h ∧
      7/10 ≤ real (glo a b) ∧ real (ghi a b) ≤ 8/10 := by
  obtain ⟨a,b,ha,hb,e⟩ := locate (test:=midCell) [9300,9650,9900] (by decide +kernel) l u
  obtain ⟨x,y⟩ := of_decide_eq_true e
  refine ⟨a,b,ha,hb,?_,?_⟩
  · apply le_trans (b:=real (7*10^17)) (by norm_num [real,Round.scale])
    exact div_le_div_of_nonneg_right (by exact_mod_cast x) sp.le
  · apply le_trans (b:=real (8*10^17)) _ (by norm_num [real,Round.scale])
    exact div_le_div_of_nonneg_right (by exact_mod_cast y) sp.le

end SignCells

namespace Base
variable (D : Base n m q h X long) (hh : 10000 ≤ h)
include D hh

lemma supplemental_gap (ht : 0 < t) (hu : 10000*t ≤ 1201*h) :
    7*W n ≤ 10*h*demand n q t ∧ 10*h*demand n q t ≤ 8*W n := by
  obtain ⟨a,b,l,u,e,f⟩ := SignCells.central_gap (h:=h) (i:=h-t) (by omega) (by omega)
  have v := (D.high_size hh).gap_bounds hh (by omega) l u
  have w : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have low := (le_div_iff₀ w).mp (e.trans v.1)
  have high := (div_le_iff₀ w).mp (v.2.trans f)
  rw [show demand n q t = layerGap n m (h-t) by
        rw [demand,if_neg ht.ne'];exact D.type_gap (by omega)]
  constructor
  · exact_mod_cast (show 7*(W n:ℝ) ≤ 10*h*(layerGap n m (h-t):ℝ) by linarith only [low])
  exact_mod_cast (show 10*h*(layerGap n m (h-t):ℝ) ≤ 8*(W n:ℝ) by linarith only [high])

lemma supplemental_moment {a : ℕ} (ha : 10000*a ≤ 1201*h) :
    7*W n*((a+1)*a) ≤ 20*h*(∑ t ∈ range (a+1), demand n q t * t) ∧
    20*h*(∑ t ∈ range (a+1), demand n q t * t) ≤ 8*W n*((a+1)*a) := by
  have bounds (t : ℕ) (ht : t ∈ range (a+1)) :
      7*W n*t ≤ 10*h*(demand n q t*t) ∧ 10*h*(demand n q t*t) ≤ 8*W n*t := by
    rcases Nat.eq_zero_or_pos t with rfl|p
    · simp
    rw [mem_range] at ht
    obtain ⟨e,f⟩ := D.supplemental_gap hh p (by omega)
    rw [← mul_assoc]
    exact ⟨Nat.mul_le_mul_right _ e,Nat.mul_le_mul_right _ f⟩
  have lo := sum_le_sum (s:=range (a+1)) (fun t ht => (bounds t ht).1)
  have hi := sum_le_sum (s:=range (a+1)) (fun t ht => (bounds t ht).2)
  rw [← mul_sum,← mul_sum] at lo hi
  have e := sum_range_id_mul_two (a+1)
  rw [Nat.add_sub_cancel] at e
  rw [← e]
  constructor <;> linarith only [lo,hi]

lemma high_volume_lower : (48/10000:ℝ) * (W n*h:ℝ) ≤ D.book.extraVolume := by
  let a := 1189*h/10000
  have x : 1188*h ≤ 10000*a := by dsimp [a];omega
  have y : 10000*a ≤ 1189*h := by dsimp [a];omega
  have m := (D.supplemental_moment hh (a:=a) (by omega)).1
  have z := D.volume_lower (a:=a) (by omega)
    (fun t ht => D.high_picked_empty hh (by omega))
  have b : firstCount n q ≤ W n :=
    (Nat.sub_le _ _).trans (Nat.choose_le_middle _ _)
  have c := Nat.mul_le_mul_left (20*h) (z.trans (Nat.add_le_add_left b _))
  have e := Nat.mul_le_mul_right (W n) (Nat.pow_le_pow_left x 2)
  have g := Nat.mul_le_mul_right (W n*h) hh
  have w : 48 * (W n*h) ≤ 10000*D.book.extraVolume := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < h by omega)
    linarith only [m,c,e,g,Nat.zero_le (W n*a),Nat.zero_le (W n*h)]
  exact le_trans (le_of_eq (by ring : (48/10000:ℝ) * (W n*h:ℝ) = (48 * (W n*h:ℝ))/10000))
    ((div_le_iff₀' (by norm_num : (0:ℝ)<10000)).mpr (by exact_mod_cast w))

lemma high_volume_upper : (D.book.extraVolume:ℝ) ≤ (61/10000:ℝ) * (W n*h:ℝ) := by
  let a := 1201*h/10000
  have x : 10000*(a+1) ≤ 1202*h := by dsimp [a];omega
  have y : 10000*a ≤ 1201*h := by dsimp [a];omega
  have m := (D.supplemental_moment hh y).2
  have z := D.volume_upper (b:=a) (by omega)
    (fun t ht hu => D.high_aux_empty hh (by dsimp [a] at ht;omega) hu)
  have c := Nat.mul_le_mul_left (20*h) z
  have e := Nat.mul_le_mul_right (W n) (Nat.pow_le_pow_left x 2)
  have g := Nat.mul_le_mul_right (W n*h) hh
  have w : 10000*D.book.extraVolume ≤ 61*(W n*h) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < h by omega)
    linarith only [m,c,e,g,Nat.zero_le (W n*a),Nat.zero_le (W n*h),Nat.zero_le (W n)]
  rw [div_mul_eq_mul_div,le_div_iff₀' (by norm_num : (0:ℝ)<10000)]
  exact_mod_cast w

theorem high_additions : HighExtras D.book :=
  ⟨fun _ hi => D.high_supplement_cap hh (by omega),D.high_volume_lower hh,D.high_volume_upper hh⟩

end Base

end Furedi.Outer.Design
