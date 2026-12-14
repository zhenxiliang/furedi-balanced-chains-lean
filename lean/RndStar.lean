import RndPass

/-! For a tuple with no isolated query set, take a maximal pairwise disjoint
subfamily. Both it and its complement dominate the tuple. Keeping the smaller
one as roots leaves at least half the choices subject to overlap savings. -/
namespace Furedi.Rnd
open Finset TestRounding
open scoped Classical
noncomputable section
variable {I J α : Type} [Fintype J]

/-- No enumeration of connected components is needed. -/
theorem small_roots (Q : J → Finset I)
    (h : ∀ j, ∃ i, i ≠ j ∧ ¬ Disjoint (Q j) (Q i)) :
    ∃ S : Finset J, 2*S.card ≤ Fintype.card J ∧
      ∀ j ∈ Sᶜ, ¬ Disjoint (Q j) (S.biUnion Q) := by
  let ind (S : Finset J) := ∀ j ∈ S, ∀ i ∈ S, i ≠ j → Disjoint (Q j) (Q i)
  let f := (univ : Finset J).powerset.filter ind
  have h0 : ∅ ∈ f := by simp [f,ind]
  obtain ⟨S,hS,hm⟩ := exists_max_image f card ⟨∅,h0⟩
  have hi := (mem_filter.mp hS).2
  by_cases le : 2*S.card ≤ Fintype.card J
  · refine ⟨S,le,?_⟩
    intro j hj dis
    have hn := mem_compl.mp hj
    have hd := (disjoint_biUnion_right _ _ _).mp dis
    have hs : insert j S ∈ f := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      intro k hk i hi' ne
      rcases mem_insert.mp hk with rfl|hkk <;> rcases mem_insert.mp hi' with rfl|hil
      · exact (ne rfl).elim
      · exact hd _ hil
      · exact (hd _ hkk).symm
      · exact hi k hkk i hil ne
    have lt := hm _ hs
    rw [card_insert_of_not_mem hn] at lt
    omega
  · refine ⟨Sᶜ,by rw [card_compl]; omega,?_⟩
    intro j hj dis
    rw [compl_compl] at hj
    obtain ⟨i,hij,hd⟩ := h j
    by_cases h' : i ∈ S
    · exact hd (hi j hj i h' hij)
    · exact hd ((disjoint_biUnion_right _ _ _).mp dis i (mem_compl.mpr h'))

section Sum
variable [Fintype α]

/-- Sum a single freely selected coordinate first. Multiplying by the number
of possible choices avoids any assumption that the choice type is inhabited. -/
theorem sum_update (j : J) (G H : (J → α) → ℝ) (b : ℝ)
    (h : ∀ u, (∑ a, G (Function.update u j a)) ≤ b * H u) :
    Fintype.card α * (∑ u, G u) ≤ b * ∑ u, H u := by
  let swap := fun z : (J → α) × α => (Function.update z.1 j z.2, z.1 j)
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext
    · funext i
      by_cases hi : i = j
      · simp [swap,hi]
      · simp [swap,Function.update_of_ne hi]
    · simp [swap]
  have e := Equiv.sum_comp (inv.toPerm swap) (fun z => G z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  change (∑ u, ∑ a, G (Function.update u j a)) = ∑ u, ∑ _a : α, G u at e
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at e
  rw [←e,mul_sum]
  exact sum_le_sum fun u _ => h u

end Sum

section Stars
variable {X : Type} [Fintype X]
variable (p : I → Law X) (A : I → X → Prop) (Q : α → Finset I)

def queries (S : Finset J) (u : J → α) := S.biUnion fun j => Q (u j)

omit [Fintype J] in
theorem queries_union (S T : Finset J) (u : J → α) :
    queries Q (S ∪ T) u = queries Q S u ∪ queries Q T u := by
  ext v
  simp only [queries,mem_biUnion,mem_union]
  constructor
  · rintro ⟨j,hj|hj,hv⟩
    · exact Or.inl ⟨j,hj,hv⟩
    · exact Or.inr ⟨j,hj,hv⟩
  · rintro (⟨j,hj,hv⟩|⟨j,hj,hv⟩)
    · exact ⟨j,Or.inl hj,hv⟩
    · exact ⟨j,Or.inr hj,hv⟩

omit [Fintype J] in
theorem queries_update {S : Finset J} (u : J → α) {j : J} (hj : j ∉ S) (a : α) :
    queries Q S (Function.update u j a) = queries Q S u := by
  apply biUnion_congr rfl
  intro i hi
  rw [Function.update_of_ne (by rintro rfl; exact hj hi)]

omit [Fintype J] in
theorem queries_insert {S : Finset J} (u : J → α) {j : J} (hj : j ∉ S) (a : α) :
    queries Q (insert j S) (Function.update u j a) = Q a ∪ queries Q S u := by
  change (insert j S).biUnion _ = _
  rw [biUnion_insert,Function.update_self]
  exact congrArg _ (queries_update Q u hj a)

theorem queries_bound (hq : ∀ a, (Q a).card ≤ 11) (S : Finset J) (u : J → α) :
    (queries Q S u).card ≤ 11 * Fintype.card J := by
  refine (card_biUnion_le_card_mul S _ 11 fun i _ => hq (u i)).trans ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_univ _)

def linked (S T : Finset J) (u : J → α) : Prop :=
  ∀ j ∈ T, ¬ Disjoint (Q (u j)) (queries Q S u)

/-- Contributions with specified roots S and further choices T. -/
def pay (S T : Finset J) (u : J → α) : ℝ :=
  if linked Q S T u then wt p A (queries Q (S ∪ T) u) else 0

omit [Fintype J] in
theorem pay_nn (S T : Finset J) (u : J → α) : 0 ≤ pay p A Q S T u := by
  unfold pay
  split
  · exact wt_nn _ _ _
  · exact le_rfl

omit [Fintype J] in
theorem pay_empty (S : Finset J) (u : J → α) :
    pay p A Q S ∅ u = wt p A (queries Q S u) := by simp [pay,linked]

omit [Fintype J] in
theorem pay_insert {S T : Finset J} (u : J → α) {j : J}
    (hjs : j ∉ S) (hjt : j ∉ T) (a : α) :
    pay p A Q S (insert j T) (Function.update u j a) ≤
      if ¬ Disjoint (Q a) (queries Q (S ∪ T) u) then
        wt p A (Q a \ queries Q (S ∪ T) u) * pay p A Q S T u else 0 := by
  have hj : j ∉ S ∪ T := by simp [hjs,hjt]
  unfold pay
  rw [union_insert,queries_insert Q u hj,wt_split]
  split
  · next h =>
      have h' := h j (mem_insert_self _ _)
      rw [Function.update_self,queries_update Q u hjs] at h'
      have hdis : ¬ Disjoint (Q a) (queries Q (S ∪ T) u) := by
        rw [queries_union]
        exact fun hd => h' (hd.mono_right subset_union_left)
      have l : linked Q S T u := by
        intro i hi
        have hi' := h i (mem_insert_of_mem hi)
        rw [queries_update Q u hjs,Function.update_of_ne (by rintro rfl; exact hjt hi)] at hi'
        exact hi'
      rw [if_pos hdis,if_pos l]
  · split
    · exact mul_nonneg (wt_nn _ _ _) (pay_nn p A Q S T u)
    · exact le_rfl

variable [Fintype α]

theorem root_sum {B : ℝ} (hb : 0 ≤ B) (hq : ∀ a, (Q a).card ≤ 11)
    (ht : ∀ U : Finset I, U.card ≤ 11 * Fintype.card J →
      ∑ a, wt p A (Q a \ U) ≤ B) (S : Finset J) :
    (Fintype.card α : ℝ)^S.card * (∑ u, wt p A (queries Q S u)) ≤
      (Fintype.card α : ℝ)^Fintype.card J * B^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [queries,wt,Fintype.card_fun]
  | @insert j S hj ih =>
    have step := sum_update (α := α) j (fun u => wt p A (queries Q (insert j S) u))
      (fun u => wt p A (queries Q S u)) B fun u => by
        simp only [queries_insert Q u hj, wt_split,←sum_mul]
        exact mul_le_mul_of_nonneg_right (ht _ (queries_bound Q hq S u)) (wt_nn _ _ _)
    rw [card_insert_of_not_mem hj,pow_succ,pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left step (by positivity)).trans ?_
    rw [mul_left_comm,mul_comm B,mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ih hb

theorem star_sum {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) (hq : ∀ a, (Q a).card ≤ 11)
    (ht : ∀ U : Finset I, U.card ≤ 11 * Fintype.card J →
      ∑ a, wt p A (Q a \ U) ≤ B)
    (ho : ∀ U : Finset I, U.card ≤ 11 * Fintype.card J →
      ∑ a with ¬Disjoint (Q a) U, wt p A (Q a \ U) ≤ C)
    (S T : Finset J) (hd : Disjoint S T) :
    (Fintype.card α : ℝ)^(S.card+T.card) * (∑ u, pay p A Q S T u) ≤
      (Fintype.card α : ℝ)^Fintype.card J * B^S.card * C^T.card := by
  induction T using Finset.induction_on with
  | empty => simpa only [pay_empty,card_empty,add_zero,pow_zero,mul_one]
      using root_sum p A Q hb hq ht S
  | @insert j T hj ih =>
    obtain ⟨hjs,hst⟩ := disjoint_insert_right.mp hd
    have step := sum_update (α := α) j (pay p A Q S (insert j T)) (pay p A Q S T) C
      fun u => by
        refine (sum_le_sum fun a _ => pay_insert p A Q u hjs hj a).trans ?_
        rw [←sum_filter,←sum_mul]
        exact mul_le_mul_of_nonneg_right (ho _ (queries_bound Q hq _ u)) (pay_nn _ _ _ _ _ _)
    rw [card_insert_of_not_mem hj,←Nat.add_assoc,pow_succ,pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left step (by positivity)).trans ?_
    rw [mul_left_comm,mul_comm C,mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (ih hst) hc

end Stars
end
end Furedi.Rnd
