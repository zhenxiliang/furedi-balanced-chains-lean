import DetShape
import FGraph
import UScale

/-!
# Proxy pairs and the one-edge case
Separate the direct routes, whose two proxies already form a selected
edge. Each such edge comes from at most two stars of original edges.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical
noncomputable section

variable {n r : ℕ} {p q : ℝ} {S : Finset (Cube n)} {z : Quad n} {w : Edge n}

def proxies (r : ℕ) (S : Finset (Cube n)) : Finset (Quad n) :=
  (edges n r ×ˢ (univ : Finset (Edge n))).filter fun z =>
    z.2 ∈ ((upper r z.1.1 ∩ S) ×ˢ (lower r z.1.2 ∩ S))

def shortcut (r : ℕ) (S : Finset (Cube n)) :=
  (proxies r S).filter fun z => ¬ GoodQuad r z

def longPairs (r : ℕ) (S : Finset (Cube n)) := (proxies r S).filter (GoodQuad r)

def charge (p q : ℝ) (S : Finset (Cube n)) (e : Edge n) : ℝ :=
  1 + mark S e.1 / p + mark S e.2 / q

def cost (p q : ℝ) (S : Finset (Cube n)) (u : Cube n → ℝ) (z : Quad n) : ℝ :=
  charge p q S z.1 * |u z.2.1 - u z.2.2|

def energy (S : Finset (Cube n)) (u : Cube n → ℝ) (w : Edge n) : ℝ :=
  mark S w.1 * mark S w.2 * |u w.1 - u w.2|

theorem mark_nn (S : Finset (Cube n)) (v : Cube n) : 0 ≤ mark S v := by
  unfold mark
  split <;> norm_num

theorem energy_nn (S : Finset (Cube n)) (u : Cube n → ℝ) (w : Edge n) :
    0 ≤ energy S u w :=
  mul_nonneg (mul_nonneg (mark_nn _ _) (mark_nn _ _)) (abs_nonneg _)

theorem energy_eq (u : Cube n → ℝ) (hl : w.1 ∈ S) (hr : w.2 ∈ S) :
    energy S u w = |u w.1 - u w.2| := by simp [energy,mark,hl,hr]

theorem charge_nn (hp : 0 < p) (hq : 0 < q) (S : Finset (Cube n)) (w : Edge n) :
    0 ≤ charge p q S w :=
  add_nonneg (add_nonneg zero_le_one (div_nonneg (mark_nn _ _) hp.le))
    (div_nonneg (mark_nn _ _) hq.le)

theorem cost_nn (hp : 0 < p) (hq : 0 < q) (S : Finset (Cube n)) (u : Cube n → ℝ)
    (z : Quad n) : 0 ≤ cost p q S u z :=
  mul_nonneg (charge_nn hp hq _ _) (abs_nonneg _)

theorem mem_proxies :
    z ∈ proxies r S ↔ z.1 ∈ edges n r ∧
      (z.2.1 ∈ upper r z.1.1 ∧ z.2.1 ∈ S) ∧ (z.2.2 ∈ lower r z.1.2 ∧ z.2.2 ∈ S) := by
  simp only [proxies,mem_filter,mem_product,mem_inter,mem_univ,and_true]

theorem proxy_sum (r : ℕ) (p q : ℝ) (S : Finset (Cube n)) (u : Cube n → ℝ) :
    (∑ z ∈ proxies r S, cost p q S u z) =
    ∑ e ∈ edges n r, (1 + mark S e.1 / p + mark S e.2 / q) *
      ∑ a ∈ upper r e.1 ∩ S, ∑ b ∈ lower r e.2 ∩ S, |u a - u b| := by
  rw [proxies,sum_filter,sum_product]
  apply sum_congr rfl
  intro e _
  dsimp only
  rw [sum_ite_mem,univ_inter,sum_product]
  simp only [cost,charge,mul_sum]

private theorem coincides (hz : z ∈ shortcut r S) : z.2.1 = z.1.2 ∨ z.2.2 = z.1.1 := by
  obtain ⟨hp,hg⟩ := mem_filter.mp hz
  obtain ⟨he,ha,hb⟩ := mem_proxies.mp hp
  by_contra! h
  exact hg ⟨he,ha.1,hb.1,h⟩

private def directEdge (z : Quad n) : Edge n := (z.2.2,z.2.1)

private theorem direct_mem (hz : z ∈ shortcut r S) : directEdge z ∈ edges n r := by
  obtain ⟨he,ha,hb⟩ := mem_proxies.mp (mem_filter.mp hz).1
  have h₁ := in_lower.mp hb.1
  have h₂ := in_upper.mp ha.1
  apply in_edges.mpr
  refine ⟨h₁.1,h₂.1,?_⟩
  change z.2.2 ⊆ z.2.1
  rcases coincides hz with h|h
  · rw [h]
    exact h₁.2
  · rw [h]
    exact h₂.2

private theorem direct_card (S : Finset (Cube n)) (hw : w ∈ edges n r) :
    ((shortcut r S).filter fun z => directEdge z = w).card ≤ 2*n := by
  let A := (lower r w.2).image fun x => ((x,w.2),(w.2,w.1))
  let B := (upper r w.1).image fun y => ((w.1,y),(w.2,w.1))
  have hs : ((shortcut r S).filter fun z => directEdge z = w) ⊆ A ∪ B := by
    intro z hz
    obtain ⟨hz,hwz⟩ := mem_filter.mp hz
    have he := in_edges.mp (mem_proxies.mp (mem_filter.mp hz).1).1
    unfold A B
    rw [← hwz]
    rcases coincides hz with h|h
    · apply mem_union_left
      apply mem_image.mpr
      refine ⟨z.1.1,?_,?_⟩
      · change z.1.1 ∈ lower r z.2.1
        rw [h]
        exact in_lower.mpr ⟨he.1,he.2.2⟩
      · exact Prod.ext (Prod.ext rfl h) rfl
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨z.1.2,?_,?_⟩
      · change z.1.2 ∈ upper r z.2.2
        rw [h]
        exact in_upper.mpr he.2
      · exact Prod.ext (Prod.ext h rfl) rfl
  apply (card_le_card hs).trans
  apply (card_union_le A B).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  obtain ⟨hl,hu,_⟩ := in_edges.mp hw
  rw [lower_card hu,upper_card hl]
  have hy := card_le_univ w.2
  rw [hu,Fintype.card_fin] at hy
  omega

private theorem charge_bound (hn : U.Big n) (hp : eta n ≤ p) (hq : eta n ≤ q)
    (S : Finset (Cube n)) (e : Edge n) : charge p q S e ≤ 3*n := by
  have lim {y : ℝ} (hy : eta n ≤ y) (v : Cube n) : mark S v / y ≤ n := by
    rw [div_le_iff₀ (hn.e_pos.trans_le hy),mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right hy hn.pos.le)
    apply le_trans _ hn.en
    unfold mark
    split <;> norm_num
  unfold charge
  linarith only [lim hp e.1,lim hq e.2,hn.real]

theorem direct_bound (hn : U.Big n) (hp : eta n ≤ p) (hq : eta n ≤ q)
    (r : ℕ) (S : Finset (Cube n)) (u : Cube n → ℝ) :
    (∑ z ∈ shortcut r S, cost p q S u z) ≤
      6*(n:ℝ)^2 * ∑ w ∈ edges n r, energy S u w := by
  have hm : ∀ z ∈ shortcut r S, directEdge z ∈ edges n r := fun _ h => direct_mem h
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro w hw
  have he := energy_nn S u w
  have hc : (((shortcut r S).filter fun z => directEdge z = w).card:ℝ) ≤ 2*n := by
    exact_mod_cast direct_card S hw
  apply (sum_le_card_nsmul _ _ (3*n*energy S u w) ?_).trans
  · rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    exact le_of_eq (by ring)
  intro z hz
  obtain ⟨hz,hzw⟩ := mem_filter.mp hz
  obtain ⟨_,ha,hb⟩ := mem_proxies.mp (mem_filter.mp hz).1
  subst w
  rw [energy_eq u hb.2 ha.2]
  unfold cost directEdge
  dsimp only
  rw [abs_sub_comm (u z.2.2)]
  exact mul_le_mul_of_nonneg_right (charge_bound hn hp hq _ _) (abs_nonneg _)

end
end Furedi.Det
