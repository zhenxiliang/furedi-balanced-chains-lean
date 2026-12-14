import EXFarScore

/-!
# Inclusion matching of two families across a middle edge

The hypotheses are one-sided bounds on correction minus density. A more
general version takes nonnegativity of the combined edge score directly.
The proof covers repeated labels and empty families on either side.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
set_option maxHeartbeats 800000

/-- One side of the joint edge test. -/
def OneSide (u : ℕ) (B : ℝ) (m : Cube n → ℝ) (p : ℝ) : Prop :=
  ∀ e ∈ edges n u, correction u B m e.1 e.2 - delta u B m e.1 ≤ p

lemma FarBounds.oneSide {B : ℝ} {m : Cube n → ℝ} (h : FarBounds u B m) :
    OneSide u B m (1/2) := by
  intro e he
  have a := (abs_le.mp (h.vertex e.1 (in_lev.mpr (in_edges.mp he).1))).1
  have b := (abs_le.mp (h.edge e he)).2
  linarith

lemma score_of_bounds {B p q : ℝ} {m M : Cube n → ℝ}
    (hx : OneSide u B m p) (hy : OneSide (n-(u+1)) B M q) (hpq : p+q ≤ 1)
    (he : (z,y) ∈ edges n u) : 0 ≤ farScore u B m M z y := by
  have a := hx _ he
  have b := hy _ (edge_compl he)
  dsimp only at a b
  unfold farScore
  linarith

variable {α β : Type*} [Fintype α] [Fintype β] {X : α → Cube n} {Y : β → Cube n}

lemma extension_any (hX : ∀ a, (X a).card ≤ u) (hz : z.card = u) :
    ∑ a, Route.step (X a) u z =
      (Fintype.card α:ℝ) * (1 + delta u (Fintype.card α) (counts X) z) / n.choose u := by
  by_cases h : Fintype.card α = 0
  · letI := Fintype.card_eq_zero_iff.mp h
    simp [h]
  exact extension_marginal hX le_rfl hz (Nat.pos_of_ne_zero h)

def goUp (hu : u ≤ n) (hX : ∀ a, (X a).card ≤ u) :
    Transport X (fun z : ↥(lev n u) => z.val)
      (fun _ => 1) (fun z => ∑ a, Route.step (X a) u z.val) where
  weight a z := Route.step (X a) u z.val
  nonneg _ _ := Route.nonneg _ _ _
  support _ _ h := (step_support h).1
  row a := by rw [sum_lev,step_sum_lev (hX a) hu]
  col _ := rfl

def goDown (hu : u ≤ n) (hY : ∀ b, u ≤ (Y b).card) :
    Transport (fun y : ↥(lev n u) => y.val) Y
      (fun y => ∑ b, Route.step (Y b)ᶜ (n-u) y.valᶜ) (fun _ => 1) where
  weight y b := Route.step (Y b)ᶜ (n-u) y.valᶜ
  nonneg _ _ := Route.nonneg _ _ _
  support _ _ h := compl_subset_compl.mp (step_support h).1
  row _ := rfl
  col b := by
    have k : (Y b)ᶜ.card ≤ n-u := by rw [cube_compl_card]; exact Nat.sub_le_sub_left (hY b) _
    rw [sum_lev n u (fun y => Route.step (Y b)ᶜ (n-u) yᶜ),
      sum_lev_compl hu (Route.step (Y b)ᶜ (n-u)),step_sum_lev k (Nat.sub_le _ _)]

/-- The explicit transport on the intermediate ranks. The weight of each
endpoint index before the first and after the last stage is one. -/
def farMiddle (hu : u < n) (hX : ∀ a, (X a).card ≤ u) (hY : ∀ b, u+1 ≤ (Y b).card)
    (hc : Fintype.card α = Fintype.card β)
    (hs : ∀ e ∈ edges n u, 0 ≤ farScore u (Fintype.card α)
      (counts X) (counts fun b => (Y b)ᶜ) e.1 e.2) :
    Transport (fun z : ↥(lev n u) => z.val) (fun y : ↥(lev n (u+1)) => y.val)
      (fun z => ∑ a, Route.step (X a) u z.val)
      (fun y => ∑ b, Route.step (Y b)ᶜ (n-(u+1)) y.valᶜ) where
  weight z y := farWeight u (Fintype.card α) (counts X) (counts fun b => (Y b)ᶜ) z.val y.val
  nonneg z y := by
    unfold farWeight
    split
    · rename_i h
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs (z.val,y.val)
        (in_edges.mpr ⟨in_lev.mp z.property,in_lev.mp y.property,h⟩))) (Nat.cast_nonneg _)
    · exact le_rfl
  support z y hn := by
    by_contra h
    simp [farWeight,h] at hn
  row z := by
    rw [farWeight_out hu (in_lev.mp z.property),extension_any hX (in_lev.mp z.property)]
  col y := by
    have hY' (b) : (Y b)ᶜ.card ≤ n-(u+1) := by
      rw [cube_compl_card]
      exact Nat.sub_le_sub_left (hY b) _
    have e : y.valᶜ.card = n-(u+1) := by rw [cube_compl_card,in_lev.mp y.property]
    rw [farWeight_in hu (in_lev.mp y.property),hc,
      extension_any (X:=fun b => (Y b)ᶜ) hY' e]

/-- End-to-end transport by composition, including the case of zero
mass at some intermediate vertices. -/
def farTransport (hu : u < n) (hX : ∀ a, (X a).card ≤ u) (hY : ∀ b, u+1 ≤ (Y b).card)
    (hc : Fintype.card α = Fintype.card β)
    (hs : ∀ e ∈ edges n u, 0 ≤ farScore u (Fintype.card α)
      (counts X) (counts fun b => (Y b)ᶜ) e.1 e.2) :
    Transport X Y (fun _ => 1) (fun _ => 1) :=
  ((goUp hu.le hX).comp (farMiddle hu hX hY hc hs)).comp (goDown hu hY)

/-- Uniform probability coupling for nonempty sides, with the vacuous
zero matrix when both sides are empty. -/
def farUniform (hu : u < n) (hX : ∀ a, (X a).card ≤ u) (hY : ∀ b, u+1 ≤ (Y b).card)
    (hc : Fintype.card α = Fintype.card β)
    (hs : ∀ e ∈ edges n u, 0 ≤ farScore u (Fintype.card α)
      (counts X) (counts fun b => (Y b)ᶜ) e.1 e.2) :
    Transport X Y (fun _ => 1/(Fintype.card α:ℝ)) (fun _ => 1/(Fintype.card β:ℝ)) := by
  simpa only [hc,mul_one] using
    (farTransport hu hX hY hc hs).scale (1/(Fintype.card α:ℝ)) (by positivity)

theorem far_perfect_of_score (hu : u < n) (hX : ∀ a, (X a).card ≤ u)
    (hY : ∀ b, u+1 ≤ (Y b).card) (hc : Fintype.card α = Fintype.card β)
    (hs : ∀ e ∈ edges n u, 0 ≤ farScore u (Fintype.card α)
      (counts X) (counts fun b => (Y b)ᶜ) e.1 e.2) :
    ∃ f : α ≃ β, ∀ a, X a ⊆ Y (f a) :=
  (farTransport hu hX hY hc hs).perfect

theorem far_perfect_of_bounds (hu : u < n) (hX : ∀ a, (X a).card ≤ u)
    (hY : ∀ b, u+1 ≤ (Y b).card) (hc : Fintype.card α = Fintype.card β) (p q : ℝ)
    (hx : OneSide u (Fintype.card α) (counts X) p)
    (hy : OneSide (n-(u+1)) (Fintype.card β) (counts fun b => (Y b)ᶜ) q)
    (hpq : p+q ≤ 1) :
    ∃ f : α ≃ β, ∀ a, X a ⊆ Y (f a) := by
  apply far_perfect_of_score hu hX hY hc
  rw [← hc] at hy
  rintro ⟨z,y⟩ he
  exact score_of_bounds hx hy hpq he

theorem far_perfect_half (hu : u < n) (hX : ∀ a, (X a).card ≤ u)
    (hY : ∀ b, u+1 ≤ (Y b).card) (hc : Fintype.card α = Fintype.card β)
    (hx : OneSide u (Fintype.card α) (counts X) (1/2))
    (hy : OneSide (n-(u+1)) (Fintype.card β) (counts fun b => (Y b)ᶜ) (1/2)) :
    ∃ f : α ≃ β, ∀ a, X a ⊆ Y (f a) :=
  far_perfect_of_bounds hu hX hY hc _ _ hx hy (by norm_num)

theorem far_perfect (hu : u < n) (hX : ∀ a, (X a).card ≤ u)
    (hY : ∀ b, u+1 ≤ (Y b).card) (hc : Fintype.card α = Fintype.card β)
    (hx : FarBounds u (Fintype.card α) (counts X))
    (hy : FarBounds (n-(u+1)) (Fintype.card β) (counts fun b => (Y b)ᶜ)) :
    ∃ f : α ≃ β, ∀ a, X a ⊆ Y (f a) :=
  far_perfect_half hu hX hY hc hx.oneSide hy.oneSide

end Furedi.ExactFlow
