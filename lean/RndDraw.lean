import RndBudget

/-! Independent quota groups. Uniform laws on valid colourings are invariant
under swapping any two vertices in the same group. -/
namespace Furedi.Rnd
open Finset TestRounding
open scoped Classical
noncomputable section
variable {I R X : Type} [Fintype I] [Fintype X] {n : ℕ}

def uniformOn (B : X → Prop) (h : ∃ x, B x) : Law X where
  w x := if B x then 1 / ((univ.filter B).card : ℝ) else 0
  nn _ := by split <;> positivity
  total := by
    obtain ⟨x,hx⟩ := h
    have hp : 0 < ((univ.filter B).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    field_simp

theorem uniform_pos {B : X → Prop} {h : ∃ x, B x} {x : X}
    (pos : 0 < (uniformOn B h).w x) : B x := by
  by_contra a
  simp [uniformOn,a] at pos

namespace Scheme.Split
variable {S : Scheme n I R X} (P : S.Split)

def urn (g : S.Group) : Law (I → X) :=
  uniformOn (consistent (layer P.key g) (S.amount g)) (by
    obtain ⟨x,hx⟩ := P.witness
    exact ⟨x,hx g⟩)

def draw (ω : S.Group → I → X) (i : I) := ω (P.key i) i

theorem draw_consistent {ω : S.Group → I → X} (good : ∀ g, 0 < (P.urn g).w (ω g))
    (g : S.Group) : consistent (layer P.key g) (S.amount g) (P.draw ω) := by
  have h : consistent (layer P.key g) (S.amount g) (ω g) := uniform_pos (good g)
  intro a
  rw [←h a]
  congr 1
  ext i
  by_cases eq : P.key i = g <;> simp [draw,eq]

theorem draw_exact {ω : S.Group → I → X} (good : ∀ g, 0 < (P.urn g).w (ω g)) :
    S.Exact (P.draw ω) := P.exact_of_consistent _ (P.draw_consistent good)

theorem swap_key {i j : I} (e : P.key i = P.key j) (k : I) :
    P.key (Equiv.swap i j k) = P.key k := by
  by_cases h : k = i
  · simp [h,e]
  by_cases h' : k = j
  · simp [h',e]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

theorem swap_urn {i j : I} (e : P.key i = P.key j) (g : S.Group) (x : I → X) :
    (P.urn g).w (fun k => x (Equiv.swap i j k)) = (P.urn g).w x := by
  have eq (a : X) :
      ((layer P.key g).filter (fun k => x (Equiv.swap i j k) = a)).card =
        ((layer P.key g).filter (fun k => x k = a)).card := by
    apply card_equiv (Equiv.swap i j)
    intro k
    simp only [mem_filter,mem_layer,P.swap_key e]
  have iff : consistent (layer P.key g) (S.amount g) (fun k => x (Equiv.swap i j k)) ↔
      consistent (layer P.key g) (S.amount g) x := by
    simp only [consistent,eq]
  simp only [urn,uniformOn,iff]

local instance (priority := 2000) groupEq : DecidableEq S.Group := fun _ _ => Classical.propDecidable _

variable [Fintype R]

/-- Partial observation and an additional specified colour. -/
def record (s : Finset I) (x : I → X) (ω : S.Group → I → X) : Prop :=
  ∀ k ∈ s, P.draw ω k = x k

def more (s : Finset I) (x : I → X) (a : X) (i : I) (ω : S.Group → I → X) : Prop :=
  P.record s x ω ∧ P.draw ω i = a

theorem swap_prob {s : Finset I} (x : I → X) (a : X) {i j : I}
    (hi : i ∉ s) (hj : j ∉ s) (e : P.key i = P.key j) :
    (joint P.urn).prob (P.more s x a i) = (joint P.urn).prob (P.more s x a j) := by
  let swap := fun (ω : S.Group → I → X) (g : S.Group) (k : I) => ω g (Equiv.swap i j k)
  have inv : Function.Involutive swap := by
    intro ω
    funext g k
    simp [swap]
  have eq (ω) : (joint P.urn).w (swap ω) = (joint P.urn).w ω :=
    prod_congr rfl fun g _ => P.swap_urn e g (ω g)
  have h (ω) : P.more s x a i (swap ω) ↔ P.more s x a j ω := by
    apply and_congr
    · apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      have hki : k ≠ i := by rintro rfl; exact hi hk
      have hkj : k ≠ j := by rintro rfl; exact hj hk
      simp [draw,swap,Equiv.swap_apply_of_ne_of_ne hki hkj]
    · simp [draw,swap,e]
  unfold Law.prob Law.avg
  rw [← Equiv.sum_comp (inv.toPerm swap) (fun ω => (joint P.urn).w ω *
    if P.more s x a i ω then (1:ℝ) else 0)]
  apply sum_congr rfl
  intro ω _
  change (joint P.urn).w (swap ω) * (if P.more s x a i (swap ω) then (1:ℝ) else 0) = _
  rw [eq]
  simp only [h]

/-- Counting all occurrences of a fixed colour recovers its exact quota,
including the already exposed observations. -/
theorem sum_more (s : Finset I) (x : I → X) (a : X) (g : S.Group) :
    ∑ i ∈ layer P.key g, (joint P.urn).prob (P.more s x a i) =
      S.amount g a * (joint P.urn).prob (P.record s x) := by
  unfold Law.prob Law.avg
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro ω _
  by_cases h : (joint P.urn).w ω = 0
  · simp [h]
  have hp := lt_of_le_of_ne ((joint P.urn).nn ω) (Ne.symm h)
  have hv := P.draw_consistent (joint_pos hp) g a
  by_cases f : P.record s x ω
  · rw [← mul_sum]
    simp only [more,f,true_and,↓reduceIte,sum_boole,hv,mul_one,one_mul,mul_comm]
  · simp [more,f]

theorem more_le (s : Finset I) (x : I → X) (a : X) {i : I}
    (hi : i ∉ s) (hs : s.card ≤ n^20) :
    ((S.size (P.key i):ℝ)-(n:ℝ)^20) * (joint P.urn).prob (P.more s x a i) ≤
      S.amount (P.key i) a * (joint P.urn).prob (P.record s x) := by
  let U := layer P.key (P.key i)
  have h : S.size (P.key i) ≤ (U \ s).card + n^20 := by
    rw [←P.count]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hs _)
  have h' : (S.size (P.key i):ℝ)-(n:ℝ)^20 ≤ (U \ s).card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right h' ((joint P.urn).prob_nn _)).trans ?_
  rw [←P.sum_more,←nsmul_eq_mul,←sum_const]
  refine le_trans (b := ∑ j ∈ U \ s, (joint P.urn).prob (P.more s x a j)) ?_ ?_
  · apply sum_le_sum
    intro j hj
    have hk := (mem_layer _ _ _).mp (mem_sdiff.mp hj).1
    exact (P.swap_prob x a hi (mem_sdiff.mp hj).2 hk.symm).le
  · exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => (joint P.urn).prob_nn _

end Scheme.Split
end
end Furedi.Rnd
