import GMSigns
import RWFourLoss

/-!
# Supplemental mass from height 400 onward

The first unit tiles cost at most W/h labels of positive type.
The total number of remaining labels is at most W/10. Using these
bounds for the two end corrections keeps the moment estimates valid
without any per-height computation.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Real ExactFlow
variable {a b : ℕ}
set_option exponentiation.threshold 4096
open Medium
open Round (real sp)
namespace Base
variable (D : Base n m q h X long) (hh : 400 ≤ h)
include D hh

lemma mid_supplemental_gap (ht : 0 < t) (hu : 10000*t ≤ 1250*h) :
    7*W n ≤ 10*h*demand n q t ∧ 10*h*demand n q t ≤ 8*W n := by
  obtain ⟨a,b,l,u,e,f⟩ := Medium.central_gap (h:=h) (i:=h-t) (by omega) (by omega)
  have v := (D.mid_size hh).mid_gap_bounds hh (by omega) l u
  have w : (0:ℝ) < W n := Nat.cast_pos.mpr (ExactFlow.width_pos _)
  have low := (le_div_iff₀ w).mp (e.trans v.1)
  have high := (div_le_iff₀ w).mp (v.2.trans f)
  rw [show demand n q t = layerGap n m (h-t) by
        rw [demand,if_neg ht.ne'];exact D.type_gap (by omega)]
  constructor
  · exact_mod_cast (show 7*(W n:ℝ) ≤ 10*h*(layerGap n m (h-t):ℝ) by linarith only [low])
  exact_mod_cast (show 10*h*(layerGap n m (h-t):ℝ) ≤ 8*(W n:ℝ) by linarith only [high])

lemma mid_supplemental_moment {a : ℕ} (ha : 10000*a ≤ 1250*h) :
    7*W n*((a+1)*a) ≤ 20*h*(∑ t ∈ range (a+1), demand n q t * t) ∧
    20*h*(∑ t ∈ range (a+1), demand n q t * t) ≤ 8*W n*((a+1)*a) := by
  have bounds (t : ℕ) (ht : t ∈ range (a+1)) :
      7*W n*t ≤ 10*h*(demand n q t*t) ∧ 10*h*(demand n q t*t) ≤ 8*W n*t := by
    rcases Nat.eq_zero_or_pos t with rfl|p
    · simp
    rw [mem_range] at ht
    obtain ⟨e,f⟩ := D.mid_supplemental_gap hh p (by omega)
    rw [← mul_assoc]
    exact ⟨Nat.mul_le_mul_right _ e,Nat.mul_le_mul_right _ f⟩
  have lo := sum_le_sum (s:=range (a+1)) (fun t ht => (bounds t ht).1)
  have hi := sum_le_sum (s:=range (a+1)) (fun t ht => (bounds t ht).2)
  rw [← mul_sum,← mul_sum] at lo hi
  have e := sum_range_id_mul_two (a+1)
  rw [Nat.add_sub_cancel] at e
  rw [← e]
  constructor <;> linarith only [lo,hi]


lemma first_small : h * firstCount n q ≤ W n := by
  have a := (D.mid_rod_window hh (i:=1) (a:=0) (b:=25) (by norm_num)
    (by omega) (by omega) (by omega)).2.trans Medium.first_rod
  rw [D.rods_one,div_le_one (Nat.cast_pos.mpr (width_pos _))] at a
  exact_mod_cast a

lemma pool_large : 45*W n ≤ 100*n.choose (q-1) := by
  have e : 45/100 ≤ real (rlo 10025) := by
    have f : 45*10^16 ≤ rlo 10025 := by decide +kernel
    apply le_trans (b:=real (45*10^16)) (by norm_num [real,Round.scale])
    exact div_le_div_of_nonneg_right (by exact_mod_cast f) sp.le
  have a := e.trans ((D.mid_size hh).mid_rank_bounds hh (i:=h+1) (a:=0)
    (by omega) (by omega) (by omega)).1
  rw [ratioAt,layerSize,show m-(h+1)=q-1 by have := D.params.cut;omega,
    le_div_iff₀ (Nat.cast_pos.mpr (width_pos _))] at a
  exact_mod_cast (show 45*(W n:ℝ) ≤ 100*(n.choose (q-1):ℝ) by linarith only [a])

lemma small_surplus : 10*(∑ t ∈ range h, auxCount n q h X long t) ≤ W n := by
  have := D.surplus_total
  have := D.pool_large hh
  have := D.pool_le
  omega

lemma mid_total_upper {b : ℕ} (hb : b < h) (l : 1250*h ≤ 10000*(b+1)) :
    10*D.book.extraVolume ≤ 10*(∑ t ∈ range (b+1), demand n q t*t) + W n := by
  have c : (∑ t ∈ range h, auxCount n q h X long t*t) =
      ∑ t ∈ range (b+1), auxCount n q h X long t*t := by
    symm
    apply sum_subset (range_mono hb)
    intro t ht he
    rw [mem_range] at ht he
    rw [D.mid_aux_empty hh (by omega) ht,zero_mul]
  have a : (∑ t ∈ range (b+1), auxCount n q h X long t*t) ≤
      ∑ t ∈ range (b+1), demand n q t*t := by
    apply sum_le_sum
    intro t ht
    have e := D.surplus_plus (t:=t) (by rw [mem_range] at ht;omega)
    exact Nat.mul_le_mul_right _ (by omega)
  have := D.small_surplus hh
  have := D.fixed_and_pairs
  rw [D.volume_exact,c]
  split <;> omega

lemma mid_volume_lower : (42/10000:ℝ) * (W n*h:ℝ) ≤ D.book.extraVolume := by
  let a := 1125*h/10000
  have x : 1100*h ≤ 10000*a := by dsimp [a];omega
  have y : 10000*a ≤ 1125*h := by dsimp [a];omega
  have m := (D.mid_supplemental_moment hh (a:=a) (by omega)).1
  have z := D.volume_lower (a:=a) (by omega)
    (fun t ht => D.mid_picked_empty hh (by omega))
  have c := Nat.mul_le_mul_left (20*h) z
  have e := Nat.mul_le_mul_right (W n) (Nat.pow_le_pow_left x 2)
  have g := Nat.mul_le_mul_right (W n) (Nat.pow_le_pow_left hh 2)
  have w : 42 * (W n*h) ≤ 10000*D.book.extraVolume := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < h by omega)
    linarith only [m,c,e,g,D.first_small hh,Nat.zero_le (W n*a),Nat.zero_le (W n)]
  exact le_trans (le_of_eq (by ring : (42/10000:ℝ) * (W n*h:ℝ) = (42 * (W n*h:ℝ))/10000))
    ((div_le_iff₀' (by norm_num : (0:ℝ)<10000)).mpr (by exact_mod_cast w))

lemma mid_volume_upper : (D.book.extraVolume:ℝ) ≤ (68/10000:ℝ) * (W n*h:ℝ) := by
  let a := 1250*h/10000
  have x : 10000*(a+1) ≤ 1275*h := by dsimp [a];omega
  have y : 10000*a ≤ 1250*h := by dsimp [a];omega
  have m := (D.mid_supplemental_moment hh y).2
  have z := D.mid_total_upper hh (b:=a) (by omega) (by dsimp [a];omega)
  have c := Nat.mul_le_mul_left (2*h) z
  have e := Nat.mul_le_mul_right (W n) (Nat.pow_le_pow_left x 2)
  have g := Nat.mul_le_mul_right (W n*h) hh
  have w : 10000*D.book.extraVolume ≤ 68*(W n*h) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < h by omega)
    linarith only [m,c,e,g,Nat.zero_le (W n*a),Nat.zero_le (W n*h),Nat.zero_le (W n)]
  rw [div_mul_eq_mul_div,le_div_iff₀' (by norm_num : (0:ℝ)<10000)]
  exact_mod_cast w

theorem mid_additions : MidExtras D.book (42/10000) (68/10000) :=
  ⟨fun _ hi => D.mid_supplement_cap hh (by omega),D.mid_volume_lower hh,D.mid_volume_upper hh⟩

end Base

end Furedi.Outer.Design
