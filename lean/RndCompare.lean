import RndDraw
import RndPass

/-! Compare probabilities of complete local observations first, then pass
to arbitrary local events by summing over the observed words. -/
namespace Furedi.Rnd
open Finset Real TestRounding
open scoped Classical
noncomputable section
variable {Ω Y I R X : Type} [Fintype Ω] [Fintype Y] [Fintype I] [Fintype X] {n : ℕ}

theorem law_fibres (p : Law Ω) (g : Ω → Y) (B : Y → Prop) :
    p.prob (fun ω => B (g ω)) = ∑ y with B y, p.prob (fun ω => g ω = y) := by
  unfold Law.prob Law.avg
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [←mul_sum]
  by_cases h : B (g ω) <;> simp [h]

def agree (s : Finset I) (x y : I → X) : Prop := ∀ i ∈ s, y i = x i

theorem reference (p : I → Law X) (s : Finset I) (x : I → X) :
    (joint p).prob (agree s x) = ∏ i ∈ s, (p i).w (x i) := by
  let A := fun (i : I) (a : X) => a = x i
  have e (i) : (p i).prob (A i) = (p i).w (x i) := by
    unfold Law.prob Law.avg
    rw [sum_eq_single (x i)]
    · simp [A]
    · intro a _ ha
      simp [A,ha]
    · simp
  have h : (joint p).prob (agree s x) = (joint p).avg (pass A s) := by
    unfold Law.prob pass agree A
    congr 1
    funext y
    split <;> simp_all
  rw [h,avg_pass]
  simp only [wt,e]

theorem local_compare (q : Law Ω) (draw : Ω → I → X) (p : I → Law X)
    (s : Finset I) (A : (I → X) → Prop) (ha : Local s A)
    (h : ∀ x, q.prob (fun ω => agree s x (draw ω)) ≤ 2 * (joint p).prob (agree s x)) :
    q.prob (fun ω => A (draw ω)) ≤ 2 * (joint p).prob A := by
  let word := fun (x : I → X) (i : s) => x i
  let B := fun y : s → X => ∃ x, word x = y ∧ A x
  have eq : A = fun x => B (word x) := by
    funext x
    apply propext
    refine ⟨fun hx => ⟨x,rfl,hx⟩,?_⟩
    rintro ⟨y,e,hy⟩
    exact (ha y x (fun i hi => congrFun e ⟨i,hi⟩)).mp hy
  have ew (x y : I → X) : word y = word x ↔ agree s x y := by
    refine ⟨fun e i hi => congrFun e ⟨i,hi⟩,?_⟩
    intro hx
    funext i
    exact hx _ i.2
  rw [eq,law_fibres q (fun ω => word (draw ω)) B,law_fibres (joint p) word B,mul_sum]
  apply sum_le_sum
  intro y hy
  have hB : B y := by simpa only [mem_filter,mem_univ,true_and] using hy
  obtain ⟨x,rfl,_⟩ := hB
  have e1 : (fun ω => word (draw ω) = word x) = (fun ω => agree s x (draw ω)) :=
    funext fun ω => propext (ew x (draw ω))
  have e2 : (fun y => word y = word x) = agree s x := funext fun y => propext (ew x y)
  rw [e1,e2]
  exact h x

theorem multiple_pow (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n^20) : (multiple n)^k ≤ 2 := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have h10 : 2 ≤ (n:ℝ)^10 :=
    h.trans (by simpa only [pow_one] using pow_le_pow_right₀ hn' (by decide : 1 ≤ 10))
  have h20 : (k:ℝ) ≤ (n:ℝ)^20 := by exact_mod_cast hk
  have frac : (k:ℝ) / (n:ℝ)^30 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,show 30 = 20+10 by rfl,pow_add]
    exact mul_le_mul h20 h10 (by norm_num) (by positivity)
  have ex : exp (1/2) ≤ 2 := by
    have a := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := 1/2) (by rw [abs_of_pos (by positivity)]; norm_num))).2
    linarith
  unfold multiple
  rw [add_comm]
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) k).trans ?_
  rw [←exp_nat_mul,mul_one_div]
  exact (exp_le_exp.mpr frac).trans ex

namespace Scheme.Split
attribute [local instance] groupEq
variable [Fintype R] {S : Scheme n I R X} (P : S.Split)

theorem more_bound (hn : 2 ≤ n) {s : Finset I} (x : I → X) (a : X) {i : I}
    (hi : i ∉ s) (hs : s.card ≤ n^20) :
    (joint P.urn).prob (P.more s x a i) ≤
      (multiple n * (S.paint i).w a) * (joint P.urn).prob (P.record s x) := by
  have hu := (joint P.urn).prob_nn (P.record s x)
  rw [Scheme.paint_w,←P.rank]
  by_cases hN : 2*n^100 ≤ (layer S.rank (P.key i).1).card
  · obtain ⟨hpos,hb⟩ := S.step_bound hn (P.key i) a hN
    apply le_of_mul_le_mul_left _ hpos
    refine (P.more_le s x a hi hs).trans ?_
    exact (mul_le_mul_of_nonneg_right hb hu).trans_eq (by ring)
  · by_cases hq : S.quota (P.key i).1 a = 0
    · have he : S.amount (P.key i) a = 0 := by simp [amount,hq]
      have hc := single_le_sum (f := fun j => (joint P.urn).prob (P.more s x a j))
        (fun _ _ => (joint P.urn).prob_nn _) (s := layer P.key (P.key i)) (a := i) (by simp)
      rw [P.sum_more,he] at hc
      simpa [hq] using hc
    · have eq := S.small _ (not_le.mp hN) a hq
      have hp : 0 < ((layer S.rank (P.key i).1).card:ℝ) := Nat.cast_pos.mpr (S.pos _)
      rw [eq,div_self hp.ne',mul_one]
      refine le_trans ?_ (le_mul_of_one_le_left hu (multiple_one n))
      exact (joint P.urn).prob_le fun _ h => h.1

theorem word_bound (hn : 2 ≤ n) (s : Finset I) (x : I → X) (hs : s.card ≤ n^20) :
    (joint P.urn).prob (P.record s x) ≤
      (multiple n)^s.card * ∏ i ∈ s, (S.paint i).w (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [record,Law.prob]
  | @insert i s hi ih =>
    have h : s.card ≤ n^20 := (card_le_card (subset_insert _ _)).trans hs
    have eq : P.record (insert i s) x = P.more s x (x i) i := by
      funext ω
      simp [record,more,and_comm]
    rw [eq,card_insert_of_not_mem hi,prod_insert hi,pow_succ]
    refine (P.more_bound hn x (x i) hi h).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih h)
      (mul_nonneg (multiple_pos _).le ((S.paint i).nn _))).trans_eq ?_
    ring

theorem prob_bound (hn : 2 ≤ n) (s : Finset I) (A : (I → X) → Prop)
    (ha : Local s A) (hs : s.card ≤ n^20) :
    (joint P.urn).prob (fun ω => A (P.draw ω)) ≤ 2 * (joint S.paint).prob A := by
  apply local_compare _ P.draw S.paint s A ha
  intro x
  rw [reference]
  exact (P.word_bound hn s x hs).trans (mul_le_mul_of_nonneg_right (multiple_pow hn hs)
    (prod_nonneg fun i _ => (S.paint i).nn _))

end Scheme.Split
end
end Furedi.Rnd
