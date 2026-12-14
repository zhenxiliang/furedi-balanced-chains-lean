import RndTail

/-! Product events and the contribution of an individual term in a centred
moment expansion. All sample spaces are finite. -/
namespace Furedi.Rnd
open Finset TestRounding
open scoped Classical
noncomputable section

variable {I X J : Type} [Fintype I] [Fintype X]

theorem prob_one (p : Law X) (A : X → Prop) : p.prob A ≤ 1 := by
  unfold Law.prob
  rw [← p.avg_const 1]
  apply p.avg_le
  intro a
  dsimp
  split <;> simp

theorem joint_prod (p : I → Law X) (f : I → X → ℝ) :
    (joint p).avg (fun x => ∏ i, f i (x i)) = ∏ i, (p i).avg (f i) := by
  simp only [Law.avg, joint, ←prod_mul_distrib]
  exact (Fintype.prod_sum fun i a => (p i).w a * f i a).symm

theorem joint_subset_prod (p : I → Law X) (f : I → X → ℝ) (S : Finset I) :
    (joint p).avg (fun x => ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, (p i).avg (f i) := by
  let g (i : I) (a : X) := if i ∈ S then f i a else 1
  have h (i : I) : (p i).avg (g i) = if i ∈ S then (p i).avg (f i) else 1 := by
    by_cases hi : i ∈ S <;> simp [g,hi]
  simpa only [h,g,prod_ite_mem,univ_inter] using joint_prod p g

def pass (A : I → X → Prop) (S : Finset I) (x : I → X) : ℝ :=
  if ∀ i ∈ S, A i (x i) then 1 else 0

omit [Fintype X] in
theorem pass_nn (A : I → X → Prop) (S : Finset I) (x : I → X) : 0 ≤ pass A S x := by
  unfold pass
  split <;> simp

omit [Fintype X] in
theorem pass_union (A : I → X → Prop) (S T : Finset I) (x : I → X) :
    pass A (S ∪ T) x = pass A S x * pass A T x := by
  simp only [pass,forall_mem_union]
  split_ifs <;> simp_all

omit [Fintype X] in
theorem pass_congr {A : I → X → Prop} {S : Finset I} {x y : I → X}
    (h : ∀ i ∈ S, x i = y i) : pass A S x = pass A S y := by
  have eq : (∀ i ∈ S, A i (x i)) ↔ ∀ i ∈ S, A i (y i) :=
    forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  simp only [pass,eq]

def wt (p : I → Law X) (A : I → X → Prop) (S : Finset I) : ℝ :=
  ∏ i ∈ S, (p i).prob (A i)

omit [Fintype I] in
theorem wt_nn (p : I → Law X) (A : I → X → Prop) (S : Finset I) : 0 ≤ wt p A S :=
  prod_nonneg fun i _ => (p i).prob_nn _

omit [Fintype I] in
theorem wt_le (p : I → Law X) (A : I → X → Prop) (S : Finset I) : wt p A S ≤ 1 :=
  prod_le_one (fun i _ => (p i).prob_nn _) fun _ _ => prob_one _ _

theorem avg_pass (p : I → Law X) (A : I → X → Prop) (S : Finset I) :
    (joint p).avg (pass A S) = wt p A S := by
  have h := joint_subset_prod p (fun i a => if A i a then 1 else 0) S
  refine Eq.trans ?_ h
  congr 1
  funext x
  rw [prod_boole]
  unfold pass
  split <;> simp_all

omit [Fintype I] in
theorem wt_union (p : I → Law X) (A : I → X → Prop) (S T : Finset I) :
    wt p A S * wt p A T ≤ wt p A (S ∪ T) := by
  have eq : wt p A (S ∪ T) * wt p A (S ∩ T) = wt p A S * wt p A T := prod_union_inter
  rw [←eq]
  exact mul_le_of_le_one_right (wt_nn _ _ _) (wt_le _ _ _)

omit [Fintype I] in
theorem wt_split (p : I → Law X) (A : I → X → Prop) (S T : Finset I) :
    wt p A (S ∪ T) = wt p A (S \ T) * wt p A T := by
  unfold wt
  rw [← prod_union sdiff_disjoint,sdiff_union_self_eq_union]

def centered (p : I → Law X) (A : I → X → Prop) (S : Finset I) (x : I → X) :=
  pass A S x - wt p A S

theorem avg_centered (p : I → Law X) (A : I → X → Prop) (S : Finset I) :
    (joint p).avg (centered p A S) = 0 := by
  unfold centered
  simp only [sub_eq_add_neg,Law.avg_add,Law.avg_const,avg_pass,add_neg_cancel]

theorem abs_centered (p : I → Law X) (A : I → X → Prop) (S : Finset I) (x : I → X) :
    |centered p A S x| ≤ pass A S x + wt p A S := by
  unfold centered
  simpa only [abs_of_nonneg (pass_nn A S x), abs_of_nonneg (wt_nn p A S)] using
    abs_sub (pass A S x) (wt p A S)

/-- Expanding the absolute centred factors one by one costs a factor of two
each. The weight of the union keeps track of repeated queries exactly. -/
theorem avg_abs_centered (p : I → Law X) (A : I → X → Prop) (Q : J → Finset I)
    (S : Finset I) (T : Finset J) :
    (joint p).avg (fun x => pass A S x * ∏ j ∈ T, |centered p A (Q j) x|) ≤
      2^T.card * wt p A (S ∪ T.biUnion Q) := by
  induction T using Finset.induction_on generalizing S with
  | empty => simp [avg_pass]
  | @insert j T hj ih =>
    rw [card_insert_of_not_mem hj,biUnion_insert]
    calc
      _ ≤ (joint p).avg (fun x =>
          pass A (S ∪ Q j) x * (∏ i ∈ T, |centered p A (Q i) x|) +
          wt p A (Q j) * (pass A S x * ∏ i ∈ T, |centered p A (Q i) x|)) := by
        apply Law.avg_le
        intro x
        rw [prod_insert hj,pass_union]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_centered p A (Q j) x)
          (prod_nonneg fun i _ => abs_nonneg _)) (pass_nn A S x)).trans ?_
        exact le_of_eq (by ring)
      _ ≤ 2^T.card * wt p A ((S ∪ Q j) ∪ T.biUnion Q) +
          wt p A (Q j) * (2^T.card * wt p A (S ∪ T.biUnion Q)) := by
        rw [Law.avg_add,Law.avg_scale]
        exact add_le_add (ih _) (mul_le_mul_of_nonneg_left (ih _) (wt_nn _ _ _))
      _ ≤ _ := by
        rw [mul_left_comm (wt p A (Q j)),pow_succ,union_assoc]
        have h := mul_le_mul_of_nonneg_left (wt_union p A (Q j) (S ∪ T.biUnion Q))
          (show (0:ℝ) ≤ 2^T.card by positivity)
        rw [←union_assoc,union_comm (Q j) S,union_assoc] at h
        linarith only [h]

theorem centered_product_le (p : I → Law X) (A : I → X → Prop) (Q : J → Finset I)
    (T : Finset J) :
    (joint p).avg (fun x => ∏ j ∈ T, centered p A (Q j) x) ≤
      2^T.card * wt p A (T.biUnion Q) := by
  refine le_trans ?_ (by simpa only [empty_union] using avg_abs_centered p A Q ∅ T)
  apply Law.avg_le
  intro x
  rw [←abs_prod]
  simp [pass,le_abs_self]

/-- An isolated choice makes its centred product average vanish. -/
theorem centered_product_zero (p : I → Law X) (A : I → X → Prop) (Q : J → Finset I)
    (T : Finset J) (j : J) (hj : j ∈ T)
    (dis : ∀ k ∈ T, k ≠ j → Disjoint (Q j) (Q k)) :
    (joint p).avg (fun x => ∏ i ∈ T, centered p A (Q i) x) = 0 := by
  rw [resample p (Q j)]
  refine Eq.trans ?_ ((joint p).avg_const 0)
  congr 1
  funext x
  let z (y : I → X) (i : I) := if i ∈ Q j then y i else x i
  have eq (y : I → X) : (∏ i ∈ T, centered p A (Q i) (z y)) =
      (∏ i ∈ T.erase j, centered p A (Q i) x) * centered p A (Q j) y := by
    rw [←prod_erase_mul _ _ hj]
    congr 1
    · apply prod_congr rfl
      intro i hi
      obtain ⟨hij,hiT⟩ := mem_erase.mp hi
      unfold centered
      rw [pass_congr (S := Q i) (x := z y) (y := x)
        (fun a ha => by simp [z,disjoint_right.mp (dis i hiT hij) ha])]
    · unfold centered
      rw [pass_congr (S := Q j) (x := z y) (y := y) (fun a ha => by simp [z,ha])]
  change (joint p).avg (fun y => ∏ i ∈ T, centered p A (Q i) (z y)) = 0
  simp only [eq,Law.avg_scale,avg_centered,mul_zero]

end
end Furedi.Rnd
