import DetRoute
import FNoise

/-!
# Variation of proxy averages
At each endpoint use the same uniform average over its selected neighbours
for every incident edge. A single comparison of double sums controls all
the differences between these averages.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical
noncomputable section

variable {n r : ℕ} {p q : ℝ} {S : Finset (Cube n)} {x : Cube n}

def avg (A : Finset (Cube n)) (u : Cube n → ℝ) : ℝ := (∑ x ∈ A, u x) / A.card

def proxy (r : ℕ) (S : Finset (Cube n)) (u : Cube n → ℝ) (x : Cube n) : ℝ :=
  avg (near r x ∩ S) u

theorem average_comparison {A B : Finset (Cube n)} (hA : 0 < (A.card:ℝ))
    (hB : 0 < (B.card:ℝ)) (u : Cube n → ℝ) :
    (A.card:ℝ) * B.card * |avg A u - avg B u| ≤ ∑ a ∈ A, ∑ b ∈ B, |u a - u b| := by
  have h : (A.card:ℝ) * B.card * (avg A u - avg B u) =
      ∑ a ∈ A, ∑ b ∈ B, (u a - u b) := by
    simp only [avg,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    field_simp
    ring
  rw [← abs_of_nonneg (mul_nonneg hA.le hB.le),← abs_mul,h]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

theorem average_single {A : Finset (Cube n)} (hA : 0 < (A.card:ℝ))
    (u : Cube n → ℝ) (x : Cube n) :
    (A.card:ℝ) * |u x - avg A u| ≤ ∑ y ∈ A, |u x - u y| := by
  simpa [avg] using average_comparison
    (A := {x}) (by simp : (0:ℝ) < (#{x} : ℕ)) hA u

variable {b : Cube n → ℝ}

theorem slot_pos (hp : 0 < p) (hq : 0 < q) (r : ℕ) (x : Cube n) :
    0 < slot r p q x := by unfold slot; split <;> assumption

theorem slot_swap (r : ℕ) (p q : ℝ) (x : Cube n) :
    slot r p q x * slot r q p x = p*q := by
  unfold slot
  split
  · rfl
  · exact mul_comm _ _

theorem slot_near {x y : Cube n} (hy : y ∈ near r x) (p q : ℝ) :
    slot r p q y = slot r q p x := by
  unfold slot
  rcases near_pair hy with ⟨hx,hy,_⟩ | ⟨hy,hx,_⟩ <;> simp [hx,hy]

theorem proxy_count (hr : Central n r) (hp : 0 < p) (hq : 0 < q)
    (hb : ∀ x ∈ nodes n r, b x = mark S x / slot r p q x)
    (hg : ∀ x ∈ nodes n r, Good r b x) (hx : x ∈ nodes n r) :
    deg r x * slot r q p x / 2 ≤ ((near r x ∩ S).card:ℝ) := by
  have hsum : (∑ y ∈ near r x, b y) = ((near r x ∩ S).card:ℝ) / slot r q p x := by
    calc
      _ = ∑ y ∈ near r x, mark S y / slot r q p x := by
        apply sum_congr rfl
        intro y hy
        rw [hb y (near_target hy),slot_near hy p q]
      _ = _ := by rw [← sum_div]; simp only [mark,sum_boole,filter_mem_eq_inter]
  have hl : 1/2 ≤ smooth r 1 b x := by
    linarith only [(abs_le.mp (hg _ hx).1).1,tiny_half]
  have he := mul_le_mul_of_nonneg_left hl (deg_nn r x)
  have hh : deg r x * smooth r 1 b x = ∑ y ∈ near r x, b y := by
    simpa only [smooth_zero] using smooth_weight hr.lt hx 0 b
  rw [hh,hsum,le_div_iff₀ (slot_pos hq hp r x)] at he
  linarith only [he]

theorem proxy_min (hr : Central n r) (hp : 0 < p) (hq : 0 < q)
    (hb : ∀ x ∈ nodes n r, b x = mark S x / slot r p q x)
    (hg : ∀ x ∈ nodes n r, Good r b x) (hx : x ∈ nodes n r) :
    n * slot r q p x / 8 ≤ ((near r x ∩ S).card:ℝ) := by
  apply le_trans _ (proxy_count hr hp hq hb hg hx)
  linarith only [mul_le_mul_of_nonneg_right (hr.deg hx) (slot_pos hq hp r x).le]

theorem proxy_edge (hr : Central n r) (hp : 0 < p) (hq : 0 < q)
    (hb : ∀ x ∈ nodes n r, b x = mark S x / slot r p q x)
    (hg : ∀ x ∈ nodes n r, Good r b x) {y : Cube n} (he : (x,y) ∈ edges n r)
    (u : Cube n → ℝ) :
    ((n:ℝ)^2*p*q/64) * |proxy r S u x - proxy r S u y| ≤
      ∑ a ∈ upper r x ∩ S, ∑ b ∈ lower r y ∩ S, |u a - u b| := by
  obtain ⟨hx,hy,_⟩ := mem_edges.mp he
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr hr.pos
  have hl := proxy_min hr hp hq hb hg (in_nodes.mpr (Or.inl hx))
  have hu := proxy_min hr hp hq hb hg (in_nodes.mpr (Or.inr hy))
  simp only [slot,hx,hy,near_left hx,near_right hy,if_true,Nat.succ_ne_self,if_false] at hl hu
  have hla : (0:ℝ) < (upper r x ∩ S).card := lt_of_lt_of_le (by positivity) hl
  have hua : (0:ℝ) < (lower r y ∩ S).card := lt_of_lt_of_le (by positivity) hu
  unfold proxy
  rw [near_left hx,near_right hy]
  apply le_trans _ (average_comparison hla hua u)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply le_trans _ (mul_le_mul hl hu (by positivity) hla.le)
  exact le_of_eq (by ring)

end
end Furedi.Det
