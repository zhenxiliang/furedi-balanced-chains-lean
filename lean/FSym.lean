import FDistance
import Mathlib.Data.Fintype.Perm

/-! Averaging over coordinate permutations. Every incidence has the same
total oscillation, and exchanging a single coordinate costs two incidences. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
set_option maxHeartbeats 1500000
variable {n r : ℕ} {x y z : Cube n}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev act (σ : Perm n) : Equiv.Perm (Cube n) := σ.finsetCongr

@[simp] theorem act_card (σ : Perm n) (x : Cube n) : (act σ x).card = x.card := by
  simp [act]
@[simp] theorem act_le (σ : Perm n) (x y : Cube n) : act σ x ⊆ act σ y ↔ x ⊆ y := by
  simp only [act,Equiv.finsetCongr_apply,map_subset_map]
theorem act_mul (σ τ : Perm n) (x) : act (σ*τ) x = act σ (act τ x) := by
  simp only [act,Equiv.finsetCongr_apply,map_map]
  rfl

theorem permute (e : x.card=y.card) : ∃ σ : Perm n, act σ x=y := by
  let p : (↥x) ≃ (↥y) := Fintype.equivOfCardEq (by simp [e])
  let q : {j // j ∉ x} ≃ {j // j ∉ y} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl];simp [e])
  let π := ((Equiv.sumCompl (· ∈ x)).symm.trans (Equiv.sumCongr p q)).trans (Equiv.sumCompl (· ∈ y))
  refine ⟨π,eq_of_subset_of_card_le ?_ (by rw [act_card,e])⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  let u : ↥x := ⟨i,hi⟩
  have e' : π i = (p u).val := by
    have z : (Equiv.sumCompl (· ∈ x)).symm i = Sum.inl u :=
      (Equiv.symm_apply_eq _).mpr rfl
    simp only [π, Equiv.trans_apply,z,Equiv.sumCongr_apply,Sum.map_inl,
      Equiv.sumCompl_apply_inl]
  change π i ∈ y
  exact e' ▸ (p u).property

theorem edges_transitive {e a : Cube n × Cube n} (he : e ∈ edges n r) (ha : a ∈ edges n r) :
    ∃ σ : Perm n, act σ e.1 = a.1 ∧ act σ e.2 = a.2 := by
  obtain ⟨i,j,k⟩ := in_edges.mp he
  obtain ⟨p,q,h⟩ := in_edges.mp ha
  obtain ⟨σ,s⟩ := permute (i.trans p.symm)
  obtain ⟨u,hu,eu⟩ := up_one ((act_le σ _ _).mpr k :
    act σ e.1 ⊆ act σ e.2) (by simp [i,j])
  rw [s] at eu hu
  obtain ⟨v,hv,ev⟩ := up_one h (by omega)
  let τ := Equiv.swap u v
  have fix : act τ a.1 = a.1 := by
    apply eq_of_subset_of_card_le _ (by rw [act_card])
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hw
    change Equiv.swap u v t ∈ a.1
    rwa [Equiv.swap_apply_of_ne_of_ne (show t ≠ u from fun e => hu (e ▸ ht)) (show t ≠ v from fun e => hv (e ▸ ht))]
  refine ⟨τ*σ,by rw [act_mul,s,fix],?_⟩
  rw [act_mul,eu,ev]
  change (insert u a.1).map τ.toEmbedding = _
  rw [map_insert,show τ.toEmbedding u = v from Equiv.swap_apply_left u v]
  exact congrArg (insert v) fix

def osc (g : Cube n → ℝ) (x y : Cube n) : ℝ :=
  ∑ σ : Perm n, |g (act σ x) - g (act σ y)|

def variation (r : ℕ) (g : Cube n → ℝ) : ℝ :=
  ∑ e ∈ edges n r, |g e.1-g e.2|

theorem osc_comm (g : Cube n → ℝ) (x y) : osc g x y = osc g y x :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem osc_triangle (g : Cube n → ℝ) (x y z) :
    osc g x z ≤ osc g x y + osc g y z := by
  unfold osc; rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem same_osc (g : Cube n → ℝ) {e a : Cube n × Cube n}
    (he : e ∈ edges n r) (ha : a ∈ edges n r) :
    osc g e.1 e.2 = osc g a.1 a.2 := by
  obtain ⟨π,u,v⟩ := edges_transitive he ha
  unfold osc
  rw [← u,← v]
  exact (Equiv.sum_comp (Equiv.mulRight π)
    (fun σ : Perm n => |g (act σ e.1)-g (act σ e.2)|)).symm.trans
      (sum_congr rfl (fun σ _ => by simp only [Equiv.coe_mulRight,act_mul]))

theorem act_variation (r) (g : Cube n → ℝ) (σ : Perm n) :
    (∑ e ∈ edges n r, |g (act σ e.1) - g (act σ e.2)|) = variation r g := by
  refine sum_equiv ((act σ).prodCongr (act σ)) ?_ (fun _ _ => rfl)
  rintro ⟨x,y⟩
  simp only [in_edges,Equiv.prodCongr_apply,Prod.map,act_le,act_card]

theorem osc_edge (g : Cube n → ℝ) {e : Cube n × Cube n} (he : e ∈ edges n r) :
    ((edges n r).card:ℝ) * osc g e.1 e.2 = (Fintype.card (Perm n):ℝ) * variation r g := by
  calc
    _ = ∑ a ∈ edges n r, osc g e.1 e.2 := by simp
    _ = ∑ a ∈ edges n r, osc g a.1 a.2 := sum_congr rfl fun a ha => same_osc g he ha
    _ = _ := by
      unfold osc
      rw [sum_comm]
      simp only [act_variation,sum_const,nsmul_eq_mul,card_univ]

end Furedi
