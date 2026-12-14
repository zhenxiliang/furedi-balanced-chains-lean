import EXCounts
import EXTransport

/-!
# Absorbing extra representatives with one full adjacent rank

A signed correction is subtracted only on the full adjacent rank.
All additional copies send their unit mass uniformly on their upper
neighbors. Every target receives the same mass, so a shortfall in total
supply needs no dummy labels.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
set_option maxHeartbeats 800000

variable {α : Type*} [Fintype α] {X : α → Cube n}

/-- View a sum over a rank subtype as a sum over its underlying finset. -/
lemma sum_lev (n j : ℕ) (f : Cube n → ℝ) :
    ∑ x : ↥(lev n j), f x.val = ∑ x ∈ lev n j, f x := by
  rw [univ_eq_attach,sum_attach]

lemma sum_edge_out (u : ℕ) (z : Cube n) (f : Cube n → ℝ) :
    (∑ y : ↥(lev n (u+1)), if z ⊆ y.val then f y.val else 0) =
      ∑ y ∈ upper u z, f y := by
  rw [sum_lev n (u+1) (fun y => if z ⊆ y then f y else 0),upper,sum_filter]

lemma sum_edge_in (u : ℕ) (y : Cube n) (f : Cube n → ℝ) :
    (∑ z : ↥(lev n u), if z.val ⊆ y then f z.val else 0) =
      ∑ z ∈ lower u y, f z := by
  rw [sum_lev n u (fun z => if z ⊆ y then f z else 0),lower,sum_filter]

lemma edge_ratio (hu : u < n) (D : ℝ) :
    ((u+1:ℕ):ℝ) * D / ((n-u:ℕ):ℝ) = n.choose u * D / n.choose (u+1) := by
  have p : (0:ℝ) < ((n-u:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have q : (0:ℝ) < n.choose (u+1) := Nat.cast_pos.mpr (Nat.choose_pos hu)
  have b : (n.choose u:ℝ) * ((n-u:ℕ):ℝ) =
      (n.choose (u+1):ℝ) * ((u+1:ℕ):ℝ) := by
    exact_mod_cast (edge_card_left n u).symm.trans (edge_card_right n u)
  rw [div_eq_div_iff p.ne' q.ne']
  linear_combination -D * b

/-- The edge weight from the full rank. -/
def fullWeight (u : ℕ) (m : Cube n → ℝ) (z y : Cube n) : ℝ :=
  if z ⊆ y then (1 - correction u (n.choose u) m z y) / ((n-u:ℕ):ℝ) else 0

/-- The complete weight matrix, retaining every label separately. -/
def shadowWeight (u : ℕ) (X : α → Cube n) :
    (↥(lev n u) ⊕ α) → ↥(lev n (u+1)) → ℝ :=
  Sum.elim (fun z y => fullWeight u (counts X) z.val y.val)
    (fun a y => Route.step (X a) (u+1) y.val)

lemma full_row (hu : u < n) (hz : z.card = u) (m : Cube n → ℝ) :
    ∑ y : ↥(lev n (u+1)), fullWeight u m z y.val = 1 := by
  unfold fullWeight
  rw [sum_edge_out u z (fun y => (1 - correction u (n.choose u) m z y) / ((n-u:ℕ):ℝ)),
    ← sum_div,sum_sub_distrib,correction_out hz,
    sum_const,nsmul_eq_mul,mul_one,upper_card hz,sub_zero]
  exact div_self (Nat.cast_ne_zero.mpr (by omega))

lemma full_col (hu : u < n) (hy : y.card = u+1) (m : Cube n → ℝ) :
    ∑ z : ↥(lev n u), fullWeight u m z.val y =
      n.choose u * (1 - delta u (n.choose u) m y) / n.choose (u+1) := by
  unfold fullWeight
  rw [sum_edge_in u y (fun z => (1 - correction u (n.choose u) m z y) / ((n-u:ℕ):ℝ)),
    ← sum_div,sum_sub_distrib,correction_in hy,
    sum_const,nsmul_eq_mul,lower_card hy,hy,← mul_sub,edge_ratio hu]

lemma shadow_row (hu : u < n) (hX : ∀ a, (X a).card ≤ u) (a : ↥(lev n u) ⊕ α) :
    ∑ y, shadowWeight u X a y = 1 := by
  cases a with
  | inl z => exact full_row hu (in_lev.mp z.property) (counts X)
  | inr a =>
    change (∑ y : ↥(lev n (u+1)), Route.step (X a) (u+1) y.val) = 1
    rw [sum_lev,step_sum_lev ((hX a).trans (Nat.le_succ _)) hu]

lemma shadow_col (hu : u < n) (hX : ∀ a, (X a).card ≤ u) (y : ↥(lev n (u+1))) :
    ∑ a, shadowWeight u X a y =
      ((n.choose u:ℝ) + Fintype.card α) / n.choose (u+1) := by
  have p : (0:ℝ) < n.choose u := Nat.cast_pos.mpr (Nat.choose_pos hu.le)
  have q : (0:ℝ) < n.choose (u+1) := Nat.cast_pos.mpr (Nat.choose_pos hu)
  have hy := in_lev.mp y.property
  rw [Fintype.sum_sum_type]
  change (∑ z : ↥(lev n u), fullWeight u (counts X) z.val y.val) +
    (∑ a, Route.step (X a) (u+1) y.val) = _
  rw [full_col hu hy,delta_step hX (Nat.le_succ _) hy]
  field_simp
  ring

/-- Only the one-sided bound on each actual edge is needed. -/
def shadowTransport (hu : u < n) (hX : ∀ a, (X a).card ≤ u)
    (hg : ∀ e ∈ edges n u, correction u (n.choose u) (counts X) e.1 e.2 ≤ 1) :
    Transport (sources u X) (fun y : ↥(lev n (u+1)) => y.val)
      (fun _ => 1) (fun _ => ((n.choose u:ℝ) + Fintype.card α) / n.choose (u+1)) where
  weight := shadowWeight u X
  nonneg a y := by
    cases a with
    | inl z =>
      change 0 ≤ fullWeight u (counts X) z.val y.val
      unfold fullWeight
      split
      · rename_i h
        apply div_nonneg _ (Nat.cast_nonneg _)
        exact sub_nonneg.mpr (hg (z.val,y.val) (in_edges.mpr
          ⟨in_lev.mp z.property,in_lev.mp y.property,h⟩))
      · exact le_rfl
    | inr a => exact Route.nonneg _ _ _
  support a y h := by
    cases a with
    | inl z =>
      change fullWeight u (counts X) z.val y.val ≠ 0 at h
      change z.val ⊆ y.val
      by_contra k
      simp [fullWeight,k] at h
    | inr a => exact (step_support (x:=X a) (j:=u+1) (y:=y.val) h).1
  row := shadow_row hu hX
  col := shadow_col hu hX

theorem shadow_matching (hu : u < n) (hX : ∀ a, (X a).card ≤ u)
    (hc : n.choose u + Fintype.card α ≤ n.choose (u+1))
    (hg : ∀ e ∈ edges n u, correction u (n.choose u) (counts X) e.1 e.2 ≤ 1) :
    ∃ f : (↥(lev n u) ⊕ α) ↪ ↥(lev n (u+1)), ∀ a, sources u X a ⊆ (f a).val := by
  apply (shadowTransport hu hX hg).matching
  intro _
  apply (div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hu))).mpr
  exact_mod_cast hc

theorem shadow_perfect (hu : u < n) (hX : ∀ a, (X a).card ≤ u)
    (hc : n.choose u + Fintype.card α = n.choose (u+1))
    (hg : ∀ e ∈ edges n u, correction u (n.choose u) (counts X) e.1 e.2 ≤ 1) :
    ∃ f : (↥(lev n u) ⊕ α) ≃ ↥(lev n (u+1)), ∀ a, sources u X a ⊆ (f a).val := by
  obtain ⟨f,hf⟩ := shadow_matching hu hX hc.le hg
  have c : Fintype.card (↥(lev n u) ⊕ α) = Fintype.card ↥(lev n (u+1)) := by
    simpa only [Fintype.card_sum,Fintype.card_coe,lev_card] using hc
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective,c⟩),hf⟩

end Furedi.ExactFlow
