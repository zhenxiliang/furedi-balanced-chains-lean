import FSym
import FEst

/-! An explicit L¹ inequality on consecutive levels. In the dual, averaging
over all coordinate permutations replaces the signed shortest-path flow. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
set_option maxHeartbeats 1800000
variable {n r : ℕ} {x y z : Cube n}

theorem closer (hs : x ∈ nodes n r) (hz : z.card=r) (ne : x ≠ z) :
    ∃ y ∈ near r x, gap y z < gap x z := by
  have dec (i : Fin n) (h : i ∈ gapset x z) : gap (toggle x i) z < gap x z := by
    rw [gap,gap,toggle_gap,toggle,if_pos h,card_erase_of_mem h]
    have := card_pos.mpr (show (gapset x z).Nonempty from ⟨_,h⟩)
    omega
  rcases in_nodes.mp hs with a|a
  · have ex : ¬z ⊆ x := fun e => ne (eq_of_subset_of_card_le e (by omega)).symm
    obtain ⟨i,hi,hx⟩ := not_subset.mp ex
    refine ⟨_,?_,dec i (mem_union_right _ (mem_sdiff.mpr ⟨hi,hx⟩))⟩
    rw [near_left a,toggle,if_neg hx,in_upper,card_insert_of_not_mem hx,a]
    exact ⟨rfl,subset_insert _ _⟩
  · obtain ⟨i,hi,hz'⟩ := exists_mem_not_mem_of_card_lt_card (by omega : z.card < x.card)
    refine ⟨_,?_,dec i (mem_union_left _ (mem_sdiff.mpr ⟨hi,hz'⟩))⟩
    rw [near_right a,toggle,if_pos hi,in_lower,card_erase_of_mem hi]
    exact ⟨by omega,erase_subset _ _⟩

theorem variation_nn (g : Cube n → ℝ) (r) : 0 ≤ variation r g :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem paths (g : Cube n → ℝ) (hz : z.card = r) (hx : x ∈ nodes n r) :
    ((edges n r).card:ℝ) * osc g x z ≤
      (n:ℝ) * (Fintype.card (Perm n):ℝ) * variation r g := by
  have nn := variation_nn g r
  suffices h : ∀ k x, gap x z ≤ k → x ∈ nodes n r →
      ((edges n r).card:ℝ) * osc g x z ≤
        (k:ℝ) * (Fintype.card (Perm n):ℝ) * variation r g from
    h n x (by simpa using card_le_univ (gapset x z)) hx
  intro k
  induction k with
  | zero =>
    intro x a _
    have eq := gap_eq_zero.mp (Nat.eq_zero_of_le_zero a)
    simp [eq,osc]
  | succ k ih =>
    intro x a hx
    by_cases ex : x=z
    · simp only [ex,osc,sub_self,abs_zero,sum_const_zero,mul_zero]
      positivity
    obtain ⟨y,hy,lt⟩ := closer hx hz ex
    have b := ih y (by omega) (near_target hy)
    have one : ((edges n r).card:ℝ)*osc g x y =
        (Fintype.card (Perm n):ℝ)*variation r g := by
      rcases near_pair hy with e|e
      · exact osc_edge g (e:=(x,y)) (in_edges.mpr e)
      rw [osc_comm]
      exact osc_edge g (e:=(y,x)) (in_edges.mpr e)
    have d := mul_le_mul_of_nonneg_left (osc_triangle g x y z)
      (Nat.cast_nonneg (α:=ℝ) (edges n r).card)
    rw [Nat.cast_succ]
    linarith only [one,b,d]

theorem act_nodes (σ : Perm n) (x) : act σ x ∈ nodes n r ↔ x ∈ nodes n r := by
  simp only [in_nodes,act_card]

theorem act_degrees (σ : Perm n) (hx : x ∈ nodes n r) :
    deg r (act σ x) = deg r x := by
  rcases in_nodes.mp hx with e|e
  · rw [deg_left ((act_card _ _).trans e),deg_left e]
  rw [deg_right ((act_card _ _).trans e),deg_right e]

theorem signed_bound (hr : r < n) (f g : Cube n → ℝ)
    (zero : (∑ x ∈ nodes n r, deg r x * f x) = 0)
    {K : ℝ} (kp : 0 ≤ K) (sm : ∀ x ∈ nodes n r, |f x| ≤ K) :
    |∑ x ∈ nodes n r, deg r x * f x * g x| ≤ 2*n*K*variation r g := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (lev n r).card by
    rw [lev_card];exact Nat.choose_pos hr.le)
  let T := ∑ x ∈ nodes n r, deg r x * f x * g x
  have a (σ : Perm n) : |T| ≤ ∑ x ∈ nodes n r,
      (deg r x*K) * |g (act σ x)-g (act σ z)| := by
    have e : T = ∑ x ∈ nodes n r,
        deg r x * f (act σ x) * (g (act σ x)-g (act σ z)) := by
      calc
        T = ∑ x ∈ nodes n r, deg r x * f x * (g x - g (act σ z)) := by
          simp only [T,mul_sub,sum_sub_distrib,← sum_mul,zero,zero_mul,sub_zero]
        _ = _ := by
          symm
          exact sum_equiv (act σ) (fun x => (act_nodes σ x).symm)
            (fun x hx => by rw [act_degrees σ hx])
    rw [e]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x hx
    rw [abs_mul,abs_mul,abs_of_nonneg (deg_nn r x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sm _ ((act_nodes σ x).mpr hx))
      (deg_nn _ _)) (abs_nonneg _)
  let m := (Fintype.card (Perm n):ℝ)
  let d := ((edges n r).card:ℝ)
  have le : m * |T| ≤ ∑ x ∈ nodes n r, deg r x*K * osc g x z := by
    have h := sum_le_sum (s:=univ) (fun σ _ => a σ)
    rw [sum_const,nsmul_eq_mul,card_univ,sum_comm] at h
    simp only [← mul_sum] at h
    exact h
  have mp : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have dp : 0 < d := Nat.cast_pos.mpr (edge_pos hr)
  apply le_of_mul_le_mul_left _ mp
  apply le_of_mul_le_mul_left _ dp
  apply le_trans (mul_le_mul_of_nonneg_left le dp.le)
  calc
    _ = ∑ x ∈ nodes n r, deg r x * K * (d * osc g x z) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ x ∈ nodes n r, deg r x * K * ((n:ℝ)*m*variation r g) := by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (paths g (in_lev.mp hz) hx) (mul_nonneg (deg_nn _ _) kp)
    _ = _ := by rw [← sum_mul,← sum_mul,sum_degree];unfold d;ring
end Furedi
