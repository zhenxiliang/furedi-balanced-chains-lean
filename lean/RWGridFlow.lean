import RWCellVolume

/-! Apply the grid double count to the ordinary coupling. -/
namespace Furedi.Outer.Design.Axes
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

variable {n m q h i l : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}
    (Z : Axes F) {G : Grid}

lemma low_eq (x : ℕ) :
    Grid.volume Z.lowRod Z.lowGoal (q+2) (h+2) (fun i l => if l-i < x then l-i else 0) =
      F.low x := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  rw [← Z.low_cell]
  by_cases hi : i < l
  · simp only [if_pos hi,mul_ite,mul_zero]
  simp [hi,Nat.sub_eq_zero_of_le (le_of_not_gt hi)]

lemma high_eq (x : ℕ) :
    Grid.volume Z.highRod Z.highGoal (q+2) (h+2) (fun i l => if i < x then i-l else 0) =
      F.high (pos x 0) := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  rw [← Z.high_cell]
  by_cases hl : l < i
  · simp [hl,pos,Prod.Lex.toLex_lt_toLex,mul_ite]
  simp [hl,Nat.sub_eq_zero_of_le (le_of_not_gt hl)]

lemma goal_eq (x : ℕ) :
    Grid.volume Z.highRod Z.highGoal (q+2) (h+2) (fun i l => if l ≤ x then i-l else 0) =
      F.byGoal x := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  rw [← Z.high_cell]
  by_cases hl : l < i
  · simp only [if_pos hl,mul_ite,mul_zero]
  simp [hl,Nat.sub_eq_zero_of_le (le_of_not_gt hl)]

lemma beforeLow (H : Z.ValidGrid false G) (x : ℕ) :
    G.beforeLow x ≤ G.S * F.low x := by
  rw [← Z.low_eq]
  exact Grid.Valid.before_low H x

lemma throughLow (H : Z.ValidGrid false G) (x : ℕ) :
    G.S * F.low (x+1) ≤ G.throughLow x := by
  rw [← Z.low_eq]
  simp only [Nat.lt_succ_iff]
  exact Grid.Valid.through_low H x

lemma beforeHigh (H : Z.ValidGrid true G) (x : ℕ) :
    G.S * F.high (pos x 0) ≤ G.beforeHigh x := by
  rw [← Z.high_eq]
  exact Grid.Valid.before_high H x

lemma throughHigh (H : Z.ValidGrid true G) (x : ℕ) :
    G.throughHigh x ≤ G.S * F.byGoal x := by
  rw [← Z.goal_eq]
  exact Grid.Valid.through_high H x

lemma high_box (H : Z.ValidGrid true G) (ha : F.Active i l) :
    ∃ e < G.N, G.z e < before Z.highRod (q+2)*G.S ∧ (G.box e).Holds i l := by
  obtain ⟨hi,hl,hp,hx⟩ := ha
  have ho : 0 < overlap Z.highRod Z.highGoal i l := by rw [← Z.high_cell,if_pos hx]; exact hp
  exact Grid.Valid.touches H hi hl ho

lemma low_box (H : Z.ValidGrid false G) (hi : i < q+2) (hl : l < h+2)
    (hp : 0 < F.flow i l) (hx : i < l) :
    ∃ e < G.N, G.z e < before Z.lowRod (q+2)*G.S ∧ (G.box e).Holds i l := by
  have ho : 0 < overlap Z.lowRod Z.lowGoal i l := by rw [← Z.low_cell,if_pos hx]; exact hp
  exact Grid.Valid.touches H hi hl ho

lemma support {L H : Grid} (low : Z.ValidGrid false L) (high : Z.ValidGrid true H)
    (extras : ∀ i, Y.d₁ < i → A.additions i = 0)
    (small : ∀ e<L.N, L.z e < before Z.lowRod (q+2)*L.S →
      (L.box e).b + 8 ≤ Y.J ∧ Y.d₀ ≤ (L.box e).lowMin ∧ (L.box e).lowMax ≤ Y.d₁)
    (deep : ∀ e<H.N, H.z e < before Z.highRod (q+2)*H.S → Y.J ≤ (H.box e).c) :
    F.Support := by
  refine ⟨extras,?_,?_⟩
  · intro i hi l hl hp hx
    obtain ⟨e,he,ha,hb⟩ := Z.low_box low hi hl hp hx
    have hs := small e he ha
    unfold Box.Holds at hb
    unfold Box.lowMin Box.lowMax at hs
    omega
  intro i hi l hl hp hx
  obtain ⟨e,he,ha,hb⟩ := Z.high_box high (i := i) (l := l) ⟨hi,hl,hp,hx⟩
  exact (deep e he ha).trans hb.2.2.1

end
end Furedi.Outer.Design.Axes
