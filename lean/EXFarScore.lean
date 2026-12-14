import EXShadow

/-!
# Joining two perturbed distributions across the middle edge

The right-hand correction is evaluated on the complementary edge.
Each side has the desired marginal by the two identities for the
one-sided correction, without independence requirements.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.ExactFlow

variable {n u r i : ℕ} {x z y : Cube n}
set_option maxHeartbeats 800000

structure FarBounds (u : ℕ) (B : ℝ) (m : Cube n → ℝ) : Prop where
  vertex : ∀ z ∈ lev n u, |delta u B m z| ≤ 1/4
  edge : ∀ e ∈ edges n u, |correction u B m e.1 e.2| ≤ 1/4

def farScore (u : ℕ) (B : ℝ) (m M : Cube n → ℝ) (z y : Cube n) : ℝ :=
  1 + (delta u B m z - correction u B m z y) +
      (delta (n-(u+1)) B M yᶜ - correction (n-(u+1)) B M yᶜ zᶜ)

def farWeight (u : ℕ) (B : ℝ) (m M : Cube n → ℝ) (z y : Cube n) : ℝ :=
  if z ⊆ y then B * farScore u B m M z y / (edges n u).card else 0

lemma cube_compl_card (x : Cube n) : xᶜ.card = n-x.card := by
  rw [card_compl,Fintype.card_fin]

lemma edge_compl (h : (z,y) ∈ edges n u) :
    (yᶜ,zᶜ) ∈ edges n (n-(u+1)) := by
  obtain ⟨hz,hy,hzy⟩ := in_edges.mp h
  dsimp only at hz hy hzy
  have := cube_card_le y
  rw [in_edges]
  dsimp only
  rw [cube_compl_card,cube_compl_card,compl_subset_compl]
  exact ⟨by omega,by omega,hzy⟩

lemma sum_lev_compl (hu : u ≤ n) (f : Cube n → ℝ) :
    ∑ x ∈ lev n u, f xᶜ = ∑ y ∈ lev n (n-u), f y := by
  refine sum_bij' (fun x _ => xᶜ) (fun y _ => yᶜ) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [in_lev,cube_compl_card,in_lev.mp hx]
  · intro y hy
    rw [in_lev,cube_compl_card,in_lev.mp hy]
    omega
  · exact fun _ _ => compl_compl _
  · exact fun _ _ => compl_compl _
  · exact fun _ _ => rfl

lemma sum_upper_compl (hu : u < n) (z : Cube n) (f : Cube n → ℝ) :
    ∑ y ∈ upper u z, f yᶜ = ∑ x ∈ lower (n-(u+1)) zᶜ, f x := by
  unfold upper lower
  rw [sum_filter,sum_filter,← sum_lev_compl hu (fun y => if y ⊆ zᶜ then f y else 0)]
  simp only [compl_subset_compl]

lemma sum_lower_compl (hu : u < n) (f : Cube n → ℝ) (y : Cube n) :
    ∑ z ∈ lower u y, f zᶜ = ∑ x ∈ upper (n-(u+1)) yᶜ, f x := by
  unfold lower upper
  rw [show n-(u+1)+1 = n-u by omega,sum_filter,sum_filter,
    ← sum_lev_compl hu.le (fun z => if yᶜ ⊆ z then f z else 0)]
  simp only [compl_subset_compl]

lemma farScore_compl (hu : u < n) (B : ℝ) (m M : Cube n → ℝ) (z y : Cube n) :
    farScore u B m M z y = farScore (n-(u+1)) B M m yᶜ zᶜ := by
  simp only [farScore,show n-(n-(u+1)+1)=u by omega,compl_compl]
  ring

lemma farScore_out (hu : u < n) (hz : z.card = u) (B : ℝ) (m M : Cube n → ℝ) :
    ∑ y ∈ upper u z, farScore u B m M z y =
      ((n-u:ℕ):ℝ) * (1 + delta u B m z) := by
  have c : zᶜ.card = n-(u+1)+1 := by rw [cube_compl_card,hz]; omega
  unfold farScore
  rw [sum_add_distrib,sum_upper_compl hu z (fun x =>
        delta (n-(u+1)) B M x - correction (n-(u+1)) B M x zᶜ),
    correction_balance c,add_zero,sum_add_distrib,sum_sub_distrib,correction_out hz,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,upper_card hz]
  ring

lemma farScore_in (hu : u < n) (hy : y.card = u+1) (B : ℝ) (m M : Cube n → ℝ) :
    ∑ z ∈ lower u y, farScore u B m M z y =
      ((u+1:ℕ):ℝ) * (1 + delta (n-(u+1)) B M yᶜ) := by
  have c : yᶜ.card = n-(u+1) := by rw [cube_compl_card,hy]
  simp_rw [farScore_compl hu B m M]
  rw [sum_lower_compl hu (farScore (n-(u+1)) B M m yᶜ),
    farScore_out (by omega) c,show n-(n-(u+1)) = u+1 by omega]

lemma farScore_nonneg {B : ℝ} {m M : Cube n → ℝ}
    (hx : FarBounds u B m) (hy : FarBounds (n-(u+1)) B M)
    (he : (z,y) ∈ edges n u) : 0 ≤ farScore u B m M z y := by
  have h := edge_compl he
  have a := (abs_le.mp (hx.vertex z (in_lev.mpr (in_edges.mp he).1))).1
  have b := (abs_le.mp (hx.edge _ he)).2
  have c := (abs_le.mp (hy.vertex yᶜ (in_lev.mpr (in_edges.mp h).1))).1
  have d := (abs_le.mp (hy.edge _ h)).2
  dsimp only at b d
  unfold farScore
  linarith

theorem farWeight_out (hu : u < n) (hz : z.card = u) (B : ℝ) (m M : Cube n → ℝ) :
    ∑ y : ↥(lev n (u+1)), farWeight u B m M z y.val =
      B * (1 + delta u B m z) / n.choose u := by
  have p : (0:ℝ) < ((n-u:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have q : (0:ℝ) < n.choose u := Nat.cast_pos.mpr (Nat.choose_pos hu.le)
  unfold farWeight
  rw [sum_edge_out u z (fun y => B * farScore u B m M z y / (edges n u).card),
    ← sum_div,← mul_sum,farScore_out hu hz,edge_card_left,Nat.cast_mul]
  field_simp
  ring

theorem farWeight_in (hu : u < n) (hy : y.card = u+1) (B : ℝ) (m M : Cube n → ℝ) :
    ∑ z : ↥(lev n u), farWeight u B m M z.val y =
      B * (1 + delta (n-(u+1)) B M yᶜ) / n.choose (n-(u+1)) := by
  have q : (0:ℝ) < n.choose (u+1) := Nat.cast_pos.mpr (Nat.choose_pos hu)
  unfold farWeight
  rw [sum_edge_in u y (fun z => B * farScore u B m M z y / (edges n u).card),
    ← sum_div,← mul_sum,farScore_in hu hy,edge_card_right,Nat.cast_mul,Nat.choose_symm hu]
  field_simp
  ring

end Furedi.ExactFlow
