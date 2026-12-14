import RndStar

/-! A general even-moment bound for the number of successful tests. -/
namespace Furedi.Rnd
open Finset TestRounding
open scoped Classical
noncomputable section
variable {I J X α : Type} [Fintype X] [Fintype J]

def roots (J : Type) [Fintype J] :=
  (univ : Finset J).powerset.filter fun S => 2*S.card ≤ Fintype.card J

theorem roots_card : (roots J).card ≤ 2^Fintype.card J := by
  refine (card_filter_le _ _).trans ?_
  rw [card_powerset,card_univ]

variable (p : I → Law X) (A : I → X → Prop) (Q : α → Finset I)

theorem contrib [Fintype I] (u : J → α) :
    (joint p).avg (fun x => ∏ j, centered p A (Q (u j)) x) ≤
      2^Fintype.card J * ∑ S ∈ roots J, pay p A Q S Sᶜ u := by
  by_cases h : ∀ j, ∃ i, i ≠ j ∧ ¬ Disjoint (Q (u j)) (Q (u i))
  · obtain ⟨S,hs,hd⟩ := small_roots (fun j => Q (u j)) h
    have hp : S ∈ roots J :=
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs⟩
    have eq : pay p A Q S Sᶜ u = wt p A (queries Q univ u) := by
      rw [pay,if_pos (show linked Q S Sᶜ u from hd),union_compl]
    refine (centered_product_le p A (fun j => Q (u j)) univ).trans ?_
    rw [card_univ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change wt p A (queries Q univ u) ≤ _
    rw [←eq]
    exact single_le_sum (f := fun S => pay p A Q S Sᶜ u) (fun _ _ => pay_nn _ _ _ _ _ _) hp
  · push_neg at h
    obtain ⟨j,hj⟩ := h
    rw [centered_product_zero p A (fun j => Q (u j)) univ j (mem_univ _) (fun i _ => hj i)]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => pay_nn _ _ _ _ _ _)

theorem split_powers {B C : ℝ} (hc : 0 ≤ C) (hbc : C ≤ B) {s t k : ℕ}
    (h : s+t = 2*k) (hs : 2*s ≤ 2*k) : B^s * C^t ≤ (B*C)^k := by
  have hb := hc.trans hbc
  have ht : t = k-s+k := by omega
  rw [ht,pow_add,←mul_assoc,mul_pow]
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hbc (k-s)) (pow_nonneg hb s)
  rw [←pow_add,show s+(k-s) = k by omega] at u
  exact mul_le_mul_of_nonneg_right u (pow_nonneg hc _)

variable [Fintype α]

theorem complete_stars {B C : ℝ} {k : ℕ} (he : Fintype.card J = 2*k)
    (hc : 0 ≤ C) (hbc : C ≤ B) (hq : ∀ a, (Q a).card ≤ 11)
    (ht : ∀ U : Finset I, U.card ≤ 11 * Fintype.card J →
      ∑ a, wt p A (Q a \ U) ≤ B)
    (ho : ∀ U : Finset I, U.card ≤ 11 * Fintype.card J →
      ∑ a with ¬Disjoint (Q a) U, wt p A (Q a \ U) ≤ C)
    (S : Finset J) (hs : S ∈ roots J) :
    ∑ u, pay p A Q S Sᶜ u ≤ (B*C)^k := by
  have hb := hc.trans hbc
  rcases isEmpty_or_nonempty α with hα|hα
  · rcases isEmpty_or_nonempty J with hj|hj
    · have hk : k = 0 := by simp at he; omega
      have hu : S = ∅ := eq_empty_of_forall_not_mem fun i => isEmptyElim i
      simp [hk,hu,pay,linked,wt,queries]
    · haveI : IsEmpty (J → α) := isEmpty_fun.mpr ⟨hj,hα⟩
      rw [sum_of_isEmpty]
      positivity
  · have ha : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hα)
    have step := star_sum p A Q hb hc hq ht ho S Sᶜ disjoint_compl_right
    rw [card_add_card_compl, mul_assoc ((Fintype.card α : ℝ)^Fintype.card J) _ _] at step
    have bound := le_of_mul_le_mul_left step (pow_pos ha _)
    exact bound.trans (split_powers hc hbc ((card_add_card_compl S).trans he)
      ((mem_filter.mp hs).2.trans_eq he))

theorem total_cost {B C : ℝ} {k : ℕ} (he : Fintype.card J = 2*k)
    (hc : 0 ≤ C) (hbc : C ≤ B) (hq : ∀ a, (Q a).card ≤ 11)
    (ht : ∀ U : Finset I, U.card ≤ 11 * Fintype.card J →
      ∑ a, wt p A (Q a \ U) ≤ B)
    (ho : ∀ U : Finset I, U.card ≤ 11 * Fintype.card J →
      ∑ a with ¬Disjoint (Q a) U, wt p A (Q a \ U) ≤ C) :
    ∑ u : J → α, (2:ℝ)^Fintype.card J * (∑ S ∈ roots J, pay p A Q S Sᶜ u) ≤
      (16 * (B*C))^k := by
  have hb := hc.trans hbc
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul (roots J)
    (fun S => ∑ u, pay p A Q S Sᶜ u) ((B*C)^k)
    (complete_stars p A Q he hc hbc hq ht ho)) (by positivity)).trans ?_
  rw [nsmul_eq_mul]
  have h : ((roots J).card : ℝ) ≤ 2^Fintype.card J := by exact_mod_cast roots_card (J := J)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity))
    (by positivity)).trans ?_
  rw [←mul_assoc,←mul_pow,he,pow_mul,←mul_pow]
  norm_num

theorem even_moment [Fintype I] {B C : ℝ} (k : ℕ)
    (hc : 0 ≤ C) (hbc : C ≤ B) (hq : ∀ a, (Q a).card ≤ 11)
    (ht : ∀ U : Finset I, U.card ≤ 11 * (2*k) →
      ∑ a, wt p A (Q a \ U) ≤ B)
    (ho : ∀ U : Finset I, U.card ≤ 11 * (2*k) →
      ∑ a with ¬Disjoint (Q a) U, wt p A (Q a \ U) ≤ C) :
    (joint p).avg (fun x => (∑ a, centered p A (Q a) x)^(2*k)) ≤ (16*(B*C))^k := by
  letI : DecidableEq (Fin (2*k)) := fun _ _ => Classical.propDecidable _
  have eq (x : I → X) : (∑ a, centered p A (Q a) x)^(2*k) =
      ∑ u : Fin (2*k) → α, ∏ j, centered p A (Q (u j)) x := by
    rw [←Fintype.prod_sum (fun (_ : Fin (2*k)) a => centered p A (Q a) x)]
    simp
  simp only [eq,Law.avg_sum]
  refine (sum_le_sum fun u _ => contrib p A Q u).trans ?_
  apply total_cost (J := Fin (2*k)) (k := k) p A Q (Fintype.card_fin (2*k)) hc hbc hq
  · rw [Fintype.card_fin]; exact ht
  · rw [Fintype.card_fin]; exact ho

theorem unrestricted {W C : ℝ} (hw : (∑ a, wt p A (Q a)) ≤ W) (hc : C ≤ W)
    (U : Finset I) (ho : ∑ a with ¬Disjoint (Q a) U, wt p A (Q a \ U) ≤ C) :
    ∑ a, wt p A (Q a \ U) ≤ 2*W := by
  rw [←sum_filter_add_sum_filter_not _ (fun a => Disjoint (Q a) U),two_mul]
  refine add_le_add ?_ (ho.trans hc)
  refine le_trans ?_ hw
  rw [sum_filter]
  apply sum_le_sum
  intro a _
  split
  · next h => rw [sdiff_eq_self_of_disjoint h]
  · exact wt_nn _ _ _

theorem markov_even [Fintype I] (k : ℕ) (F : (I → X) → ℝ) {t : ℝ} (ht : 0 < t) :
    (joint p).prob (fun x => t < |F x|) ≤
      (joint p).avg (fun x => F x ^ (2*k)) / (t^2)^k := by
  rw [le_div_iff₀ (by positivity),mul_comm,Law.prob,←Law.avg_scale]
  apply Law.avg_le
  intro x
  rw [pow_mul]
  split
  · next h =>
      rw [mul_one,←sq_abs (F x)]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ ht.le h.le _) _
  · rw [mul_zero]
    exact pow_nonneg (sq_nonneg _) _

end
end Furedi.Rnd
