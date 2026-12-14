import RWGridFlow

/-!
# Checking a whole interval of demand lengths at once

The shared positive real scale may be W, W*h or any other convenient
volume normalization. The population scales of the two grids can be
different. Every test on a stratum is one-sided and monotone in the
endpoint to which it is applied.
-/
namespace Furedi.Outer.Design
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n m q h a b d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}
    {Z : Axes F} {L H : Grid} {S : ℝ}

lemma Flow.demand_mono (F : Flow Y A) : Monotone F.demandVol := by
  intro a b hab
  apply Nat.add_le_add
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro l _
    split_ifs <;> omega
  apply sum_le_sum
  intro d _
  split_ifs <;> omega

lemma scaled_lower {s x y : ℕ} (hs : 0 < s) (he : x ≤ s*y) :
    (x:ℝ)/s ≤ y := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hs),mul_comm]
  exact_mod_cast he

lemma scaled_upper {s x y : ℕ} (hs : 0 < s) (he : s*x ≤ y) :
    (x:ℝ) ≤ y/s := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hs),mul_comm]
  exact_mod_cast he

structure Stratum (Z : Axes F) (L H : Grid) (S : ℝ) where
  a : ℕ
  b : ℕ
  cap : ℕ
  lower : ℝ
  upper : ℝ
  bottom : Y.J + (Y.d₀-1) ≤ cap
  ceiling : cap ≤ h+1
  special : cap + b + 8 ≤ Y.K₀
  period : ∀ d ∈ Y.lengths, a ≤ d → d ≤ b → Y.periodic n A.additions d →
    cap + d + 8 ≤ Y.J + Y.C d
  before : S*lower + (Y.specialTotal A : ℝ) ≤
    (L.beforeLow a : ℝ)/L.S + Y.supplements A a
  through : (L.throughLow b : ℝ)/L.S + Y.supplements A (b+1) ≤ S*upper
  early : (∀ e<H.N, H.z e < Design.before Z.highRod (q+2)*H.S →
      cap+b+8 ≤ (H.box e).a) ∨
    (H.beforeHigh (cap+b+8) : ℝ)/H.S ≤ S*lower
  late : (∀ e<H.N, H.z e < Design.before Z.highRod (q+2)*H.S →
      (H.box e).d ≤ cap) ∨
    S*upper ≤ (H.throughHigh cap : ℝ)/H.S

namespace Stratum
variable (R : Stratum Z L H S)

lemma start_bound (low : Z.ValidGrid false L) (ha : R.a ≤ d) :
    S*R.lower + (Y.specialTotal A : ℝ) ≤ F.demandVol d := by
  refine R.before.trans (le_trans ?_ (Nat.cast_le.mpr (F.demand_mono ha)))
  rw [Flow.demandVol,Nat.cast_add]
  exact add_le_add_right (scaled_lower low.scale (Z.beforeLow low R.a)) _

lemma stop_bound (low : Z.ValidGrid false L) (hb : d ≤ R.b) :
    (F.demandVol (d+1) : ℝ) ≤ S*R.upper := by
  refine le_trans (Nat.cast_le.mpr (F.demand_mono (Nat.succ_le_succ hb))) (le_trans ?_ R.through)
  rw [Flow.demandVol,Nat.cast_add]
  exact add_le_add_right (scaled_upper low.scale (Z.throughLow low R.b)) _

lemma early_bound (high : Z.ValidGrid true H) (hb : d ≤ R.b) :
    (∀ i l, F.Active i l → R.cap+d+8 ≤ i) ∨
      (F.high (pos (R.cap+d+8) 0) : ℝ) ≤ S*R.lower := by
  rcases R.early with he|he
  · left
    intro i l ha
    obtain ⟨e,he',hz,hx⟩ := Z.high_box high ha
    exact le_trans (by omega : R.cap+d+8 ≤ R.cap+R.b+8) ((he e he' hz).trans hx.1)
  right
  have hp : pos (R.cap+d+8) 0 ≤ pos (R.cap+R.b+8) 0 := by
    rw [pos,pos,Prod.Lex.toLex_le_toLex]
    dsimp only
    omega
  exact (Nat.cast_le.mpr (F.high_mono hp)).trans
    ((scaled_upper high.scale (Z.beforeHigh high _)).trans he)

lemma late_bound (high : Z.ValidGrid true H) :
    (∀ i l, F.Active i l → l ≤ R.cap) ∨ S*R.upper ≤ F.byGoal R.cap := by
  rcases R.late with he|he
  · left
    intro i l ha
    obtain ⟨e,he',hz,hx⟩ := Z.high_box high ha
    exact hx.2.2.2.trans (he e he' hz)
  exact Or.inr (he.trans (scaled_lower high.scale (Z.throughHigh high _)))

end Stratum

namespace Axes
variable (Z : Axes F)

/-- Intervals may overlap. The choice of interval for a given d does
not have to preserve any order. -/
def separate (low : Z.ValidGrid false L) (high : Z.ValidGrid true H)
    (hs : 0 < S)
    (cover : ∀ d ∈ Y.lengths, ∃ R : Stratum Z L H S, R.a ≤ d ∧ d ≤ R.b) : F.Separate where
  scale := S
  pos := hs
  cap d := if hd : d ∈ Y.lengths then (cover d hd).choose.cap else 0
  lower d := if hd : d ∈ Y.lengths then (cover d hd).choose.lower else 0
  upper d := if hd : d ∈ Y.lengths then (cover d hd).choose.upper else 0
  bottom d hd := by rw [dif_pos hd]; exact (cover d hd).choose.bottom
  ceiling d _ := by
    split
    next hd => exact (cover d hd).choose.ceiling
    exact Nat.zero_le _
  special d hd := by
    rw [dif_pos hd]
    have := (cover d hd).choose_spec.2
    have := (cover d hd).choose.special
    omega
  period d hd hp := by
    rw [dif_pos hd]
    exact (cover d hd).choose.period d hd (cover d hd).choose_spec.1 (cover d hd).choose_spec.2 hp
  before d hd := by
    rw [dif_pos hd]
    exact (cover d hd).choose.start_bound low (cover d hd).choose_spec.1
  through d hd := by
    rw [dif_pos hd]
    exact (cover d hd).choose.stop_bound low (cover d hd).choose_spec.2
  early d hd := by
    simp only [dif_pos hd]
    exact (cover d hd).choose.early_bound high (cover d hd).choose_spec.2
  late d hd := by
    simp only [dif_pos hd]
    exact (cover d hd).choose.late_bound high

end Axes
end
end Furedi.Outer.Design
