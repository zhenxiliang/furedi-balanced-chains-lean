import RWFourRatios

/-! A version of the interval and support tests with variable
supplement-volume bounds and the lower admissible height 400. -/
namespace Furedi.Outer.Design
open Finset Rewire BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {n m q h X d a b k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {F : Flow (Reserve.high h) A}
    {Z : Axes F} {L H : Grid} {lo hi : ℝ}

namespace Reserve

lemma high_special400 (hh : 400 ≤ h) (hk : k ≤ h+1) (hb : 100*b ≤ 46*h) :
    k+b+8 ≤ (high h).K₀ := by simp only [high]; omega

lemma high_period400 (hh : 400 ≤ h) (hk : k ≤ h+1) (hd : d ∈ (high h).lengths) :
    k+d+8 ≤ (high h).J + (high h).C d := by
  have he := (high_cycle400 hh hd).2.2.1
  have : 100*d ≤ 46*h := by simp only [lengths,high,mem_Icc] at hd; omega
  omega

end Reserve

structure MidInterval (Z : Axes F) (L H : Grid) (lo hi : ℝ) where
  a : ℕ
  b : ℕ
  cap : ℕ
  limit : 100*b ≤ 46*h
  floor : 34*h ≤ 100*cap
  ceiling : cap ≤ h+1
  early : (∀ e<H.N, H.z e < before Z.highRod (q+2)*H.S → cap+b+8 ≤ (H.box e).a) ∨
    (H.beforeHigh (cap+b+8) : ℝ)/H.S ≤ (L.beforeLow a : ℝ)/L.S +
      ((if 27*h < 100*a then lo else 0) - 1/100000) * (W n*h : ℝ)
  late : (∀ e<H.N, H.z e < before Z.highRod (q+2)*H.S → (H.box e).d ≤ cap) ∨
    (L.throughLow b : ℝ)/L.S + hi * (W n*h : ℝ) ≤ (H.throughHigh cap : ℝ)/H.S

namespace MidInterval
variable (I : MidInterval Z L H lo hi)

def stratum (s : Sizing n m q h X) (hh : 400 ≤ h) (E : MidExtras A lo hi) :
    Stratum Z L H 1 := by
  apply Stratum.direct I.a I.b I.cap (Reserve.high_bottom I.floor) I.ceiling
    (Reserve.high_special400 hh I.ceiling I.limit)
    (fun _ hd _ _ _ => Reserve.high_period400 hh I.ceiling hd)
  · rcases I.early with he|he
    · exact Or.inl he
    right
    rw [Stratum.lowerCut,add_sub_assoc]
    exact he.trans (add_le_add le_rfl (E.left s hh _))
  rcases I.late with he|he
  · exact Or.inl he
  right
  exact (add_le_add le_rfl (E.right _)).trans he

end MidInterval

namespace Axes
variable (Z : Axes F)

lemma high_support400 (hh : 400 ≤ h) (E : MidExtras A lo hi)
    (low : Z.ValidGrid false L) (high : Z.ValidGrid true H)
    (small : ∀ e<L.N, L.z e < before Z.lowRod (q+2)*L.S →
      100*(L.box e).b ≤ 14*h ∧ 9*h ≤ 100*(L.box e).lowMin ∧
      100*(L.box e).lowMax ≤ 46*h)
    (deep : ∀ e<H.N, H.z e < before Z.highRod (q+2)*H.S →
      h ≤ 4*(H.box e).c) : F.Support := by
  refine Z.support low high E.fits ?_ ?_
  · intro e he hx
    have := small e he hx
    have := roundUp_bounds (9*h) (show 0 < 100 by decide)
    simp only [Reserve.high]
    omega
  intro e he hx
  have := deep e he hx
  simp only [Reserve.high]
  omega

def high_separate400 (s : Sizing n m q h X) (hh : 400 ≤ h) (E : MidExtras A lo hi)
    (low : Z.ValidGrid false L) (high : Z.ValidGrid true H)
    (cover : ∀ d ∈ (Reserve.high h).lengths,
      ∃ I : MidInterval Z L H lo hi, I.a ≤ d ∧ d ≤ I.b) : F.Separate := by
  apply Z.separate low high (show (0:ℝ) < 1 by norm_num)
  intro d hd
  obtain ⟨I,ha,hb⟩ := cover d hd
  exact ⟨I.stratum s hh E,ha,hb⟩

end Axes
end
end Furedi.Outer.Design
