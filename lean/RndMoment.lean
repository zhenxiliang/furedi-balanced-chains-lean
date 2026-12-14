import RndPower
import FBase

/-! The 6400th moment for the detour counts. Each non-root query contributes
at most the assumed one-step overlap cost. -/
namespace Furedi.Rnd
open Finset Real TestRounding
open scoped Classical
noncomputable section
variable {n D : ℕ}

theorem scale32 (n : ℕ) : (scale n)^32 = n := by
  unfold scale
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem big_two (hn : 2^320 ≤ n) : 2 ≤ n :=
  le_trans (by simpa only [pow_one] using
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 320)) hn

theorem big_real (hn : 2^320 ≤ n) : 2 ≤ (n:ℝ) := by exact_mod_cast big_two hn

theorem scale_pos (hn : 2^320 ≤ n) : 0 < scale n :=
  Real.rpow_pos_of_pos (by linarith [big_real hn]) _

private theorem cast_two_pow {a : ℕ} (h : 2^a ≤ n) : (2:ℝ)^a ≤ n := by
  exact_mod_cast h

theorem block_power (hn : 2^320 ≤ n) :
    ((2:ℝ)^59 / (scale n)^8)^16 ≤ 1/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by linarith [big_real hn]
  have h : (2:ℝ)^(59*16) ≤ (n:ℝ)^3 := by
    have e := pow_le_pow_left₀ (by norm_num) (cast_two_pow hn) 3
    rw [←pow_mul] at e
    exact (pow_le_pow_right₀ (by norm_num) (by decide : 59*16 ≤ 320*3)).trans e
  rw [div_pow,←pow_mul,←pow_mul,show 8*16 = 32*4 by decide,pow_mul (scale n) 32 4,scale32]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp
  ring

theorem moment_power (hn : 2^320 ≤ n) :
    ((2:ℝ)^59 / (scale n)^8)^3200 ≤ 1/(n:ℝ)^200 := by
  have hp := scale_pos hn
  rw [show 3200=16*200 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (block_power hn) 200).trans_eq (by rw [div_pow,one_pow])

theorem overlap_small (hn : 2^320 ≤ n) {W : ℝ} (hw : 0 < W) :
    2^36 * W / (scale n)^8 ≤ W := by
  have hp := scale_pos hn
  have low : (2:ℝ)^36 ≤ (scale n)^8 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    rw [←pow_mul,←pow_mul,show 8*4 = 32 by rfl,scale32]
    exact (pow_le_pow_right₀ (by norm_num) (by decide : 36*4 ≤ 320)).trans (cast_two_pow hn)
  rw [div_le_iff₀ (by positivity),mul_comm W]
  exact mul_le_mul_of_nonneg_right low hw.le

theorem relative_cost (hn : 2^320 ≤ n) {W : ℝ} (hw : 0 < W) :
    (16*(2*W*(2^36*W/(scale n)^8)))^3200 / ((W/2^9)^2)^3200 ≤
      1/(n:ℝ)^200 := by
  have hp := scale_pos hn
  rw [←div_pow]
  have eq : 16*(2*W*(2^36*W/(scale n)^8)) / (W/2^9)^2 =
      2^59 / (scale n)^8 := by field_simp; ring
  rw [eq]
  exact moment_power hn

variable {V X α : Type} [Fintype V] [Fintype X]

/-- High-moment estimate for prescribed sets of queried vertices. The test
at a vertex can be an arbitrary subset of colours. -/
theorem high_moment (hn : 2^320 ≤ n) (p : V → Law X) (A : V → X → Prop)
    (F : Finset α) (Q : α → Finset V) {w : ℝ} (hw : 0 < w)
    (hq : ∀ a ∈ F, (Q a).card ≤ 11)
    (hm : ∀ a ∈ F, ∏ v ∈ Q a, (p v).prob (A v) = w) (hc : F.card ≤ n^D)
    (ho : ∀ S : Finset V, S.card ≤ 11*6400 →
      ∑ a ∈ F with ¬Disjoint (Q a) S, ∏ v ∈ Q a \ S, (p v).prob (A v) ≤
        2^36 * ((n:ℝ)^D*w) / (scale n)^8) :
    (joint p).prob (fun x => ((n:ℝ)^D * w)/2^9 <
      |((F.filter (fun a => ∀ v ∈ Q a, A v (x v))).card:ℝ) - F.card*w|) ≤
        1/(n:ℝ)^200 := by
  let W := (n:ℝ)^D*w
  let C := 2^36 * W / (scale n)^8
  let R : F → Finset V := fun a => Q a.1
  have hp := scale_pos hn
  have hn' : 0 < (n:ℝ) := by linarith [big_real hn]
  have hw' : 0 < W := by unfold W; positivity
  have hc' : 0 ≤ C := by unfold C; positivity
  have hcw : C ≤ W := overlap_small hn hw'
  have hw0 : (∑ a, wt p A (R a)) ≤ W := by
    have e (a : F) : wt p A (R a) = w := hm _ a.2
    simp only [e,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hw.le
  have hc0 : ∀ S : Finset V, S.card ≤ 11*(2*3200) →
      ∑ a with ¬Disjoint (R a) S, wt p A (R a \ S) ≤ C := by
    intro S hS
    have e := ho S hS
    rw [sum_filter,←sum_attach] at e
    rw [sum_filter]
    exact e
  have hq' : ∀ a, (R a).card ≤ 11 := fun a => hq _ a.2
  have b : C ≤ 2*W := by linarith only [hcw,hw']
  have h1 := even_moment p A R 3200 hc' b hq'
    (fun S hS => unrestricted p A R hw0 hcw S (hc0 S hS)) hc0
  let G : (V → X) → ℝ := fun x => ∑ a, centered p A (R a) x
  have eg (x) : G x =
      ((F.filter (fun a => ∀ v ∈ Q a, A v (x v))).card:ℝ) - F.card*w := by
    change (∑ a : F, (pass A (R a) x - wt p A (R a))) = _
    rw [sum_sub_distrib]
    have e (a : F) : wt p A (R a) = w := hm _ a.2
    simp only [e,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [←sum_boole]
    have eq : (∑ a, pass A (R a) x) = ∑ a ∈ F, pass A (Q a) x := sum_attach F (fun a => pass A (Q a) x)
    rw [eq]
    rfl
  have hmark := markov_even p 3200 G (t := W/2^9) (by positivity)
  simp only [eg] at hmark
  refine hmark.trans ?_
  simp only [←eg]
  exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (relative_cost hn hw')

end
end Furedi.Rnd

