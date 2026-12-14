import FBase

open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
variable {n i j r : ℕ} {x y z : Cube n}

def ball (x : Cube n) (t : ℕ) := univ.filter fun y : Cube n =>
  ((x \ y) ∪ (y \ x)).card ≤ t

@[simp] theorem in_ball : y ∈ ball x r ↔ ((x \ y) ∪ (y \ x)).card ≤ r := by simp [ball]

theorem ball_symm (h : y ∈ ball x r) : x ∈ ball y r := by
  simpa only [in_ball,union_comm] using h

@[simp] theorem ball_self (x : Cube n) (r) : x ∈ ball x r := by simp

theorem ball_trans (a : y ∈ ball x i) (b : z ∈ ball y j) : z ∈ ball x (i+j) := by
  have sub : (x \ z) ∪ (z \ x) ⊆ ((x \ y) ∪ (y \ x)) ∪ ((y \ z) ∪ (z \ y)) := by
    intro u
    simp only [mem_union,mem_sdiff]
    tauto
  exact in_ball.mpr ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (in_ball.mp a) (in_ball.mp b))))

theorem ball_mono (a : i ≤ j) : ball x i ⊆ ball x j :=
  fun _ h => in_ball.mpr ((in_ball.mp h).trans a)

theorem ball_up (s : x ⊆ y) (l : y.card = x.card + 1) : y ∈ ball x 1 := by
  rw [in_ball,sdiff_eq_empty_iff_subset.mpr s,empty_union,card_sdiff s,l]
  omega

theorem ball_card (x : Cube n) (t : ℕ) (le : t+1 ≤ n) : (ball x t).card ≤ n^(t+1) := by
  let f := fun y : Cube n => (x \ y) ∪ (y \ x)
  have inj : Function.Injective f := by
    intro y z eq
    ext k
    have h := Iff.of_eq (congrArg (fun Y => k ∈ Y) eq)
    simp only [f,mem_union,mem_sdiff] at h
    tauto
  have s : (ball x t).image f ⊆ (range (t+1)).biUnion (lev n) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨(f y).card,mem_range.mpr
      (Nat.lt_succ_of_le (in_ball.mp hy)),in_lev.mpr rfl⟩
  rw [← card_image_of_injective _ inj]
  apply (card_le_card s).trans
  apply card_biUnion_le.trans
  apply le_trans (sum_le_card_nsmul _ _ (n^t) ?_)
  · rw [card_range,smul_eq_mul,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ le
  intro a ha
  rw [lev_card]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_of_lt_succ (mem_range.mp ha)))
end Furedi
