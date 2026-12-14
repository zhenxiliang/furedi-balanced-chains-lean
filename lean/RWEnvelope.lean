import RWVolumes

/-!
# Separating the two ordinary prefix estimates

Only normalized real bounds for the volume before and through each
demand length are required. The stock test on each side is independent
of the other side. The special volume is charged only on the lower side.
-/
namespace Furedi.Outer.Design
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {n m q h i l d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

namespace Reserve

def specialTotal (Y : Reserve h) (A : Book n m q h long M U) :=
  ∑ d ∈ Y.lengths, Y.rare A d * (Y.K₀ - (Y.J+d))

lemma special_le (Y : Reserve h) (A : Book n m q h long M U) (k : Position) :
    Y.special A k ≤ Y.specialTotal A := by
  apply sum_le_sum
  intro d _
  split
  · exact le_rfl
  exact Nat.zero_le _

lemma rare_lt (he : 0 < Y.rare A d) : d < Y.d₀ := by
  unfold rare at he
  split at he
  · omega
  next h => exact Nat.lt_of_not_ge (fun hd => h (Or.inl hd))

end Reserve

namespace Flow
variable (F : Flow Y A)

def Active (i l : ℕ) : Prop :=
  i < q+2 ∧ l < h+2 ∧ 0 < F.flow i l ∧ l < i

def Ordered : Prop :=
  ∀ i l i' l', F.Active i l → F.Active i' l' → i < i' → l ≤ l'

def byGoal (x : ℕ) :=
  ∑ i ∈ range (q+2), ∑ l ∈ range (h+2),
    if l ≤ x then F.flow i l * (i-l) else 0

structure Support : Prop where
  extras : ∀ i, Y.d₁ < i → A.additions i = 0
  low : ∀ i<q+2, ∀ l<h+2, 0 < F.flow i l → i < l →
    i+8 ≤ Y.J ∧ Y.d₀ ≤ l-i ∧ l-i ≤ Y.d₁
  high : ∀ i<q+2, ∀ l<h+2, 0 < F.flow i l → l < i → Y.J ≤ l

/-- Common inputs for the two versions of the stock test.
A scale of W or W*h is convenient. The lower bound may be negative. -/
structure Budget where
  scale : ℝ
  pos : 0 < scale
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  cap : ℕ → ℕ
  bottom : ∀ d ∈ Y.lengths, Y.J + (Y.d₀-1) ≤ cap d
  ceiling : ∀ d≤Y.d₁, cap d ≤ h+1
  special : ∀ d ∈ Y.lengths, cap d + d + 8 ≤ Y.K₀
  period : ∀ d ∈ Y.lengths, Y.periodic n A.additions d → cap d + d + 8 ≤ Y.J + Y.C d
  before : ∀ d ∈ Y.lengths,
    scale * lower d + (Y.specialTotal A : ℝ) ≤ F.demandVol d
  through : ∀ d ∈ Y.lengths,
    (F.demandVol (d+1) : ℝ) ≤ scale * upper d

structure Envelope extends F.Budget where
  early : ∀ d ∈ Y.lengths, ∀ i l, F.Active i l → i < cap d+d+8 →
    (F.high (Design.pos i (l+1)) : ℝ) ≤ scale * lower d
  late : ∀ d ∈ Y.lengths, ∀ i l, F.Active i l → cap d < l →
    scale * upper d ≤ F.high (Design.pos i l)

/-- One test at the initial rod-length threshold and one test at the
final target threshold. Each can be dropped if that side is empty. -/
structure Separate extends F.Budget where
  early : ∀ d ∈ Y.lengths,
    (∀ i l, F.Active i l → cap d+d+8 ≤ i) ∨
    (F.high (Design.pos (cap d+d+8) 0) : ℝ) ≤ scale * lower d
  late : ∀ d ∈ Y.lengths,
    (∀ i l, F.Active i l → l ≤ cap d) ∨
    scale * upper d ≤ F.byGoal (cap d)

lemma high_mono {x y : Position} (hxy : x ≤ y) : F.high x ≤ F.high y := by
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro t _
  by_cases hx : pos a t < x
  · rw [if_pos hx,if_pos (hx.trans_le hxy)]
  rw [if_neg hx]
  exact Nat.zero_le _

variable {F}

lemma Ordered.byGoal_le (H : F.Ordered) (ha : F.Active i l) {x : ℕ} (hx : x < l) :
    F.byGoal x ≤ F.high (pos i l) := by
  apply sum_le_sum
  intro a ha'
  apply sum_le_sum
  intro t ht
  by_cases ht' : t ≤ x
  · rw [if_pos ht']
    by_cases he : 0 < F.flow a t ∧ t < a
    · have hk : pos a t < pos i l := by
        have hb : F.Active a t := ⟨mem_range.mp ha',mem_range.mp ht,he⟩
        have hn : ¬i < a := fun hi => (not_le_of_gt hx) ((H _ _ _ _ ha hb hi).trans ht')
        exact Prod.Lex.toLex_lt_toLex.mpr
          ((lt_or_eq_of_le (le_of_not_gt hn)).imp_right (fun he' => ⟨he',ht'.trans_lt hx⟩))
      rw [if_pos hk]
    have hz : F.flow a t = 0 ∨ a - t = 0 := by omega
    rcases hz with hz|hz <;> rw [hz] <;> simp
  rw [if_neg ht']
  exact Nat.zero_le _

def Separate.envelope (H : F.Separate) (O : F.Ordered) : F.Envelope where
  toBudget := H.toBudget
  early d hd i l ha hi := by
    rcases H.early d hd with e|e
    · exact ((not_le_of_gt hi) (e _ _ ha)).elim
    have he : pos i (l+1) ≤ pos (H.cap d+d+8) 0 :=
      Prod.Lex.toLex_le_toLex.mpr (Or.inl hi)
    exact (Nat.cast_le.mpr (F.high_mono he)).trans e
  late d hd i l ha hl := by
    rcases H.late d hd with e|e
    · exact ((not_le_of_gt hl) (e _ _ ha)).elim
    exact e.trans (Nat.cast_le.mpr (O.byGoal_le ha hl))

namespace Envelope
variable (H : F.Envelope)

lemma regular (hd : d ∈ Y.lengths) (hp : Y.periodic n A.additions d) :
    Y.J ≤ H.cap d ∧ H.cap d + d + 8 ≤ Y.J + Y.C d :=
  ⟨(Nat.le_add_right _ _).trans (H.bottom d hd),H.period d hd hp⟩

lemma window (hd : d ∈ Y.lengths) (ha : F.Source i l) (hc : F.Cross d i l) :
    l ≤ H.cap d ∧ H.cap d + d + 8 ≤ i := by
  rcases ha with ha|⟨t,_,hr,rfl,rfl,_⟩
  · obtain ⟨_,hx,hy⟩ := hc
    constructor
    · by_contra! he
      have eu := (H.through d hd).trans (H.late d hd i l ha he)
      have en : F.demandVol (d+1) ≤ F.high (pos i l) := by exact_mod_cast eu
      unfold supplyVol at hx
      omega
    by_contra! he
    have ea := add_le_add_left (H.early d hd i l ha he) (Y.specialTotal A : ℝ)
    have eb := H.before d hd
    have en : F.high (pos i (l+1)) + Y.specialTotal A ≤ F.demandVol d := by
      have ee : (F.high (pos i (l+1)) : ℝ) + Y.specialTotal A ≤ F.demandVol d := by
        linarith only [ea,eb]
      exact_mod_cast ee
    have := Y.special_le A (pos i (l+1))
    unfold supplyVol at hy
    omega
  have := Reserve.rare_lt hr
  have := H.bottom d hd
  exact ⟨by omega,H.special d hd⟩

def check (S : F.Support) : F.Check where
  cap := H.cap
  extras := S.extras
  low := S.low
  high := S.high
  ceiling := H.ceiling
  regular _ hd hp := H.regular hd hp
  window _ hd _ _ ha hc := H.window hd ha hc

end Envelope
end Flow
end
end Furedi.Outer.Design
