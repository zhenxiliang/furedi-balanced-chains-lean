import RWLoss
import RWDimension

/-!
# A convenient high-dimension grid interface

All numerical constants here are rational. The volume of the small
reserves is paid from the 0.00001 margin. The caps tested on ordinary
boxes also work for the cycles and the remaining special strips.
-/
namespace Furedi.Outer.Design
open Finset Rewire BooleanExtensions
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {n m q h X d a b k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {F : Flow (Reserve.high h) A}
    {Z : Axes F} {L H : Grid}

structure HighExtras (A : Book n m q h long M U) : Prop where
  cap : ∀ d, 27*h < 100*d → A.additions d = 0
  lower : (48/10000:ℝ) * (W n*h : ℝ) ≤ A.extraVolume
  upper : (A.extraVolume:ℝ) ≤ (61/10000:ℝ) * (W n*h : ℝ)

namespace HighExtras
variable (E : HighExtras A)
include E

lemma fits (d : ℕ) (hd : (Reserve.high h).d₁ < d) : A.additions d = 0 := by
  apply E.cap
  simp only [Reserve.high] at hd
  omega

lemma left (s : Sizing n m q h X) (hh : 10000 ≤ h) (a : ℕ) :
    ((if 27*h < 100*a then (48/10000:ℝ) else 0) - 1/100000) * (W n*h : ℝ) ≤
      ((Reserve.high h).supplements A a:ℝ) - (Reserve.high h).specialTotal A := by
  have hp := s.loss hh A
  have hv : 0 ≤ (W n:ℝ)*h := by positivity
  split
  next he =>
    have e := (Reserve.high h).fullPrefix_le A a
    rw [(Reserve.high h).fullPrefix_total A a E.fits
      (fun d hd => E.cap d (by omega))] at e
    have ee : (A.extraVolume:ℝ) ≤ ((Reserve.high h).supplements A a:ℝ) +
        (Reserve.high h).pickVolume A := by exact_mod_cast e
    linarith only [ee,E.lower,hp,hv]
  linarith only [Nat.cast_nonneg (α:=ℝ) ((Reserve.high h).supplements A a),
    Nat.cast_nonneg (α:=ℝ) ((Reserve.high h).pickVolume A),hp,hv]

lemma right (b : ℕ) :
    ((Reserve.high h).supplements A (b+1):ℝ) ≤ (611/100000:ℝ) * (W n*h : ℝ) := by
  have he := ((Reserve.high h).supplements_le A (b+1)).trans
    ((Reserve.high h).fullPrefix_upper A (b+1) E.fits)
  exact (Nat.cast_le.mpr he).trans (E.upper.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

end HighExtras

namespace Reserve

lemma high_bottom (hk : 34*h ≤ 100*k) :
    (high h).J + ((high h).d₀ - 1) ≤ k := by
  have := roundUp_bounds (9*h) (show 0 < 100 by decide)
  simp only [high]
  omega

lemma high_special (hh : 10000 ≤ h) (hk : k ≤ h+1) (hb : 100*b ≤ 46*h) :
    k+b+8 ≤ (high h).K₀ := by
  simp only [high]
  omega

lemma high_period (hh : 10000 ≤ h) (hk : k ≤ h+1) (hd : d ∈ (high h).lengths) :
    k+d+8 ≤ (high h).J + (high h).C d := by
  simp only [lengths,high,mem_Icc] at hd
  have e := (large_cycle (d:=d) hh (by omega) (by omega)).2.2.2.1
  simp only [high]
  omega

end Reserve

/-- One numerical length bin. No periodic cycle or row information is
required inside the per-bin test. -/
structure HighInterval (Z : Axes F) (L H : Grid) where
  a : ℕ
  b : ℕ
  cap : ℕ
  limit : 100*b ≤ 46*h
  floor : 34*h ≤ 100*cap
  ceiling : cap ≤ h+1
  early : (∀ e<H.N, H.z e < before Z.highRod (q+2)*H.S → cap+b+8 ≤ (H.box e).a) ∨
    (H.beforeHigh (cap+b+8) : ℝ)/H.S ≤ (L.beforeLow a : ℝ)/L.S +
      ((if 27*h < 100*a then (48/10000:ℝ) else 0) - 1/100000) * (W n*h : ℝ)
  late : (∀ e<H.N, H.z e < before Z.highRod (q+2)*H.S → (H.box e).d ≤ cap) ∨
    (L.throughLow b : ℝ)/L.S + (611/100000:ℝ) * (W n*h : ℝ) ≤ (H.throughHigh cap : ℝ)/H.S

namespace HighInterval
variable (I : HighInterval Z L H)

def stratum (s : Sizing n m q h X) (hh : 10000 ≤ h) (E : HighExtras A) : Stratum Z L H 1 := by
  apply Stratum.direct I.a I.b I.cap (Reserve.high_bottom I.floor) I.ceiling
    (Reserve.high_special hh I.ceiling I.limit)
    (fun _ hd _ _ _ => Reserve.high_period hh I.ceiling hd)
  · rcases I.early with he|he
    · exact Or.inl he
    right
    rw [Stratum.lowerCut,add_sub_assoc]
    exact he.trans (add_le_add le_rfl (E.left s hh _))
  rcases I.late with he|he
  · exact Or.inl he
  right
  exact (add_le_add le_rfl (E.right _)).trans he

end HighInterval

namespace Axes
variable (Z : Axes F)

lemma high_support (hh : 10000 ≤ h) (E : HighExtras A)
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

def high_separate (s : Sizing n m q h X) (hh : 10000 ≤ h) (E : HighExtras A)
    (low : Z.ValidGrid false L) (high : Z.ValidGrid true H)
    (cover : ∀ d ∈ (Reserve.high h).lengths,
      ∃ I : HighInterval Z L H, I.a ≤ d ∧ d ≤ I.b) : F.Separate := by
  apply Z.separate low high (show (0:ℝ) < 1 by norm_num)
  intro d hd
  obtain ⟨I,ha,hb⟩ := cover d hd
  exact ⟨I.stratum s hh E,ha,hb⟩

end Axes
end
end Furedi.Outer.Design
