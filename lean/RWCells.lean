import RWQuantile

/-!
# Refining a sorted integer coupling by a scaled grid

A cell, an original length, and a target length determine three
half-open intervals of scaled integer population coordinates.
Their common width is an exact accounting device for the volume
of jobs which may straddle several grid boundaries.
-/
namespace Furedi.Outer.Design.Grid
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {G : Grid} {f g : ℕ → ℕ} {n m i l e lo hi : ℕ}

lemma sum_clipped (z : ℕ → ℕ) (zero : z 0 = 0)
    (ordered : ∀ j<n, z j ≤ z (j+1)) (a b : ℕ) :
    ∑ j ∈ range n, (min b (z (j+1)) - max a (z j)) = min b (z n) - a := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [sum_range_succ,ih (fun j hj => ordered j (by omega))]
    have := ordered n (by omega)
    omega

lemma sum_scaled (G : Grid) (f : ℕ → ℕ) (n a b : ℕ) :
    ∑ i ∈ range n, (min b (before f (i+1)*G.S) - max a (before f i*G.S)) =
      min b (before f n*G.S) - a :=
  sum_clipped (fun i => before f i*G.S) (by simp)
    (fun _ _ => Nat.mul_le_mul_right _ (before_mono f (Nat.le_succ _))) _ _

def part (G : Grid) (f g : ℕ → ℕ) (e i l : ℕ) :=
  min (G.z (e+1)) (min (before f (i+1)*G.S) (before g (l+1)*G.S)) -
    max (G.z e) (max (before f i*G.S) (before g l*G.S))

namespace Valid
variable (H : G.Valid f g n m)
include H

lemma split_size (hi : i < n) (l : ℕ) :
    ∑ e ∈ range G.N, G.part f g e i l = overlap f g i l * G.S := by
  have hb := (Nat.mul_le_mul_right G.S (before_mono f (show i+1 ≤ n from hi))).trans H.finish
  simp only [part,min_comm (G.z _),max_comm (G.z _)]
  rw [sum_clipped _ H.zero H.ordered,min_eq_left (le_trans (min_le_left _ _) hb)]
  rw [overlap,Nat.sub_mul,min_mul_of_nonneg _ _ (Nat.zero_le _),max_mul_of_nonneg _ _ (Nat.zero_le _)]

lemma row_size (hi : i < n) (e : ℕ) :
    ∑ l ∈ range m, G.part f g e i l =
      min (G.z (e+1)) (before f (i+1)*G.S) - max (G.z e) (before f i*G.S) := by
  have hb := Nat.mul_le_mul_right G.S ((before_mono f (show i+1 ≤ n from hi)).trans_eq H.same)
  simp only [part,← min_assoc,← max_assoc]
  rw [sum_scaled,min_eq_left (le_trans (min_le_right _ _) hb)]

lemma cell_size (e : ℕ) :
    (∑ i ∈ range n, ∑ l ∈ range m, G.part f g e i l) =
      min (G.z (e+1)) (before f n*G.S) - G.z e := by
  rw [sum_congr rfl (fun i hi => H.row_size (mem_range.mp hi) e),sum_scaled]

lemma cell_le (e : ℕ) :
    (∑ i ∈ range n, ∑ l ∈ range m, G.part f g e i l) ≤ G.width e := by
  rw [H.cell_size]
  exact Nat.sub_le_sub_right (min_le_left _ _) _

lemma cell_full (he : e < G.N) (hf : G.full e) :
    (∑ i ∈ range n, ∑ l ∈ range m, G.part f g e i l) = G.width e := by
  rw [H.cell_size,min_eq_left (H.whole e he hf)]
  rfl

omit H in
private lemma axis_inside (ha : G.Axis f n e lo hi) (hi' : i < n)
    (hl : G.z e < before f (i+1)*G.S) (hu : before f i*G.S < G.z (e+1))
    (hp : before f i*G.S < before f (i+1)*G.S) :
    lo ≤ i ∧ i ≤ hi := by
  constructor
  · by_contra! he
    have := Nat.mul_le_mul_right G.S (before_mono f (show i+1 ≤ lo from he))
    exact (not_le_of_gt hl) (this.trans ha.1)
  by_contra! he
  have hb := Nat.mul_le_mul_right G.S (before_mono f (show hi+1 ≤ i from he))
  have he' := Nat.mul_le_mul_right G.S (before_mono f (show i+1 ≤ n from hi'))
  exact (not_le_of_gt (lt_min hu (hp.trans_le he'))) (ha.2.trans hb)

lemma inside (he : e < G.N) (hi : i < n) (hl : l < m)
    (hp : 0 < G.part f g e i l) :
    G.z e < before f n*G.S ∧ (G.box e).Holds i l := by
  have hb := Nat.mul_le_mul_right G.S (before_mono f (show i+1 ≤ n from hi))
  unfold part at hp
  have hz : G.z e < before f n*G.S := by omega
  have hr := axis_inside (H.rows e he hz) hi (by omega) (by omega) (by omega)
  have hc := axis_inside (H.cols e he hz) hl (by omega) (by omega) (by omega)
  exact ⟨hz,hr.1,hr.2,hc⟩

lemma touches (hi : i < n) (hl : l < m) (hp : 0 < overlap f g i l) :
    ∃ e < G.N, G.z e < before f n*G.S ∧ (G.box e).Holds i l := by
  have hpos : 0 < ∑ e ∈ range G.N, G.part f g e i l :=
    (Nat.mul_pos hp H.scale).trans_eq (H.split_size hi l).symm
  obtain ⟨e,he,hp'⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  exact ⟨e,mem_range.mp he,H.inside (mem_range.mp he) hi hl (Nat.pos_of_ne_zero hp')⟩

end Valid
end
end Furedi.Outer.Design.Grid
