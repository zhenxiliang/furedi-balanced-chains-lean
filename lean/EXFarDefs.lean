import EXFar
import EXDiagonal
import EXShadowConstants

/-!
# Coefficients for the one-sided estimates across a middle edge

The parameter B counts the endpoint labels, and the dimension u is the
lower of the two intermediate ranks on this side. Restricting the active
ranks to a singleton will give the numerical criterion for shorter jumps.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
open Real
variable {j k b t v : ℕ} {m m₁ m₂ : Cube n → ℝ} {p p₁ p₂ : ℕ → ℝ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {α : Type*} [Fintype α] {X : α → Cube n}

structure FarZone (n u : ℕ) : Prop where
  dim : 3000 ≤ n
  low : 44*n ≤ 100*u
  high : 44*n ≤ 100*(n-(u+1))

namespace FarZone

lemma u_min (h : FarZone n u) : 1320 ≤ u := by have := h.low; have := h.dim; omega
lemma v_min (h : FarZone n u) : 1320 ≤ n-(u+1) := by have := h.high; have := h.dim; omega
lemma lt (h : FarZone n u) : u < n := by have := h.v_min; omega
lemma dual (h : FarZone n u) : FarZone n (n-(u+1)) := by
  have := h.lt
  exact ⟨h.dim,h.high,by rw [show n-(n-(u+1)+1)=u by omega];exact h.low⟩

end FarZone

def dose (n : ℕ) : ℝ := 17*(n:ℝ)/10
def rankRatio (n r : ℕ) : ℝ := (n.choose r:ℝ) / W n
def tailRatio (n u r i : ℕ) : ℝ := (tail n u r i:ℝ) / n.choose r

def dOne (n u r : ℕ) : ℝ :=
  ∑ i ∈ range (min r (n-(u+1))), tailRatio n u r i *
    (invRoot u (u+1-r+i) * pairFactor (n-(u+1)) i)

def dTwo (n u r : ℕ) : ℝ :=
  ∑ i ∈ range (min r (n-(u+1))), tailRatio n u r i *
    (invRoot u (u+1-r+i) * invRoot (n-(u+1)) i)^2

/-- Upper bound before applying Cauchy across the active ranks. -/
def rankCost (n u r : ℕ) (B p : ℝ) : ℝ :=
  (n.choose r:ℝ) / B * (√(dose n * p) * (invRoot u r + dOne n u r) +
    dose n / 3 * dTwo n u r)

/-- Full cost of one side when all its labels have rank r. -/
def sideCost (n u r : ℕ) (B : ℝ) : ℝ :=
  √(dose n * n.choose r / B) * (invRoot u r + dOne n u r) +
    dose n * n.choose r / (3*B) * dTwo n u r

def rankNorm (n : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  √(∑ r ∈ S, rankRatio n r * (f r)^2)

def normCost (n u : ℕ) (S : Finset ℕ) (B : ℝ) : ℝ :=
  √(dose n * W n / B) * (rankNorm n S (invRoot u) + rankNorm n S (dOne n u)) +
    dose n * W n / (3*B) * (∑ r ∈ S, rankRatio n r * dTwo n u r)

lemma dose_nonneg (n : ℕ) : 0 ≤ dose n := by unfold dose;positivity

lemma rankRatio_nonneg (n r : ℕ) : 0 ≤ rankRatio n r := by unfold rankRatio;positivity

lemma rankRatio_le_one (n r : ℕ) : rankRatio n r ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr (width_pos n))).mpr
  exact_mod_cast Nat.choose_le_middle r n

lemma tailRatio_nonneg (n u r i : ℕ) : 0 ≤ tailRatio n u r i := by unfold tailRatio;positivity

lemma tailRatio_le_one (hu : u < n) (hr : r ≤ u) (i : ℕ) : tailRatio n u r i ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr (Nat.choose_pos (hr.trans hu.le)))).mpr
  exact_mod_cast tail_le_choose hu r i

lemma dOne_nonneg (n u r : ℕ) : 0 ≤ dOne n u r :=
  sum_nonneg fun _ _ => mul_nonneg (tailRatio_nonneg _ _ _ _)
    (mul_nonneg (invRoot_nonneg _ _) (pairFactor_nonneg _ _))

lemma dTwo_nonneg (n u r : ℕ) : 0 ≤ dTwo n u r :=
  sum_nonneg fun _ _ => mul_nonneg (tailRatio_nonneg _ _ _ _) (sq_nonneg _)

lemma absent_rank {S : Finset ℕ} (hX : ∀ a, (X a).card ∈ S) (hr : r ∉ S) :
    ∀ x, x.card = r → counts X x = 0 := by
  intro x hx
  have e : (univ.filter fun a => X a = x) = ∅ := by
    ext a
    simp only [mem_filter,mem_univ,true_and,not_mem_empty,iff_false]
    intro h
    have h' := hX a
    rw [h,hx] at h'
    exact hr h'
  simp [counts,e]

lemma avg_counts_nonneg (X : α → Cube n) (S : Finset (Cube n)) :
    0 ≤ avg S (counts X) :=
  div_nonneg (sum_nonneg fun _ _ => counts_nonneg _ _) (Nat.cast_nonneg _)

lemma rank_mass {S : Finset ℕ} (hX : ∀ a, (X a).card ∈ S)
    (hp : ∀ r ∈ S, avg (lev n r) (counts X) = p r) :
    (∑ r ∈ S, (n.choose r:ℝ) * p r) = Fintype.card α := by
  have h (r) (hr : r ∈ S) :
      (n.choose r:ℝ) * p r = ((univ.filter fun a => (X a).card = r).card:ℝ) := by
    rw [← hp r hr,← lev_card,card_mul_avg,sum_counts_rank]
  rw [sum_congr rfl h,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  have e : (univ.filter fun a => (X a).card ∈ S) = univ := by
    ext a
    simp [hX]
  rw [e,card_univ]

end Furedi.ExactFlow
