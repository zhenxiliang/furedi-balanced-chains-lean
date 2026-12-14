import RWStratum

/-! Direct two-sided tests on a demand interval without any auxiliary
volume variables. -/
namespace Furedi.Outer.Design
open Finset Rewire
open scoped Classical
noncomputable section

variable {n m q h a b k d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}
    {Z : Axes F} {L H : Grid}

namespace Stratum

def lowerCut (Y : Reserve h) (A : Book n m q h long M U) (L : Grid) (a : ℕ) : ℝ :=
  (L.beforeLow a : ℝ)/L.S + Y.supplements A a - Y.specialTotal A

def upperCut (Y : Reserve h) (A : Book n m q h long M U) (L : Grid) (b : ℕ) : ℝ :=
  (L.throughLow b : ℝ)/L.S + Y.supplements A (b+1)

def Early (Z : Axes F) (L H : Grid) (a b k : ℕ) : Prop :=
  (∀ e<H.N, H.z e < Design.before Z.highRod (q+2)*H.S → k+b+8 ≤ (H.box e).a) ∨
    (H.beforeHigh (k+b+8) : ℝ)/H.S ≤ lowerCut Y A L a

def Late (Z : Axes F) (L H : Grid) (b k : ℕ) : Prop :=
  (∀ e<H.N, H.z e < Design.before Z.highRod (q+2)*H.S → (H.box e).d ≤ k) ∨
    upperCut Y A L b ≤ (H.throughHigh k : ℝ)/H.S

def direct (a b k : ℕ) (floor : Y.J + (Y.d₀-1) ≤ k) (ceiling : k ≤ h+1)
    (special : k+b+8 ≤ Y.K₀)
    (period : ∀ d ∈ Y.lengths, a ≤ d → d ≤ b → Y.periodic n A.additions d →
      k+d+8 ≤ Y.J + Y.C d)
    (early : Early Z L H a b k) (late : Late Z L H b k) : Stratum Z L H 1 where
  a := a
  b := b
  cap := k
  lower := lowerCut Y A L a
  upper := upperCut Y A L b
  bottom := floor
  ceiling := ceiling
  special := special
  period := period
  before := by rw [one_mul,lowerCut,sub_add_cancel]
  through := by rw [one_mul]; exact le_rfl
  early := by rw [one_mul]; exact early
  late := by rw [one_mul]; exact late

end Stratum

namespace Axes
variable (Z : Axes F)

def direct (low : Z.ValidGrid false L) (high : Z.ValidGrid true H)
    (cover : ∀ d ∈ Y.lengths, ∃ a b k, a ≤ d ∧ d ≤ b ∧
      Y.J + (Y.d₀-1) ≤ k ∧ k ≤ h+1 ∧ k+b+8 ≤ Y.K₀ ∧
      (∀ t ∈ Y.lengths, a ≤ t → t ≤ b → Y.periodic n A.additions t → k+t+8 ≤ Y.J + Y.C t) ∧
      Stratum.Early Z L H a b k ∧ Stratum.Late Z L H b k) : F.Separate := by
  apply Z.separate low high (show (0:ℝ) < 1 by norm_num)
  intro d hd
  obtain ⟨a,b,k,ha,hb,h₀,h₁,h₂,h₃,he,hl⟩ := cover d hd
  exact ⟨Stratum.direct a b k h₀ h₁ h₂ h₃ he hl,ha,hb⟩

end Axes
end
end Furedi.Outer.Design
