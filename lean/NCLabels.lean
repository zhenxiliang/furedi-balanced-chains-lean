import NCSymmetry

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

variable {R D A L : Type} [Fintype R] [Fintype D] [Fintype L] [Fintype A]

def freq (T : Finset A) := (T.card:ℝ)/Fintype.card A
def tagged (T : Finset A) (p : Ω → R → A) (o : Ω) (x : R) := p o x∈T
def Labels (μ : Law Ω) (p : Ω → R → A) : Prop :=
  ∀ T : Finset A,Cylinder μ (tagged T p) univ (freq T)

lemma freq_nn (T : Finset A) : 0≤freq T := by unfold freq;positivity
lemma freq_le (T : Finset A) : freq T ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_univ T

lemma scale_freq (T : Finset A) : (Fintype.card A:ℝ)*freq T = T.card := by
  rcases Nat.eq_zero_or_pos (Fintype.card A) with z|e
  · have h := card_le_univ T
    rw [z] at h
    rw [z,Nat.le_zero.mp h]
    norm_num
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr e).ne'

lemma freq_compl [Nonempty A] [DecidableEq A] (T : Finset A) : freq Tᶜ = 1 - freq T := by
  have p := Nat.cast_pos (α:=ℝ) |>.mpr (Fintype.card_pos (α:=A))
  unfold freq
  rw [card_compl,Nat.cast_sub (card_le_univ _),sub_div,div_self p.ne']

lemma mark_mass (T : Finset A) (e : R ≃ A) :
    ∑ x,indicator (e x ∈ T) = (T.card:ℝ) := by
  rw [Equiv.sum_comp e (fun x => indicator (x∈T))]
  have v : (∑ i,indicator (i∈T)) = ∑ i,if i∈T then (1:ℝ) else 0 := by
    refine sum_congr rfl (fun i _ => ?_)
    by_cases m : i∈T <;> simp [indicator,m]
  rw [v,←sum_filter]
  simp

lemma perm_labels [Nonempty (R ≃ A)] :
    Labels (plain (R ≃ A)) (fun e x => e x) := by
  intro T
  refine plain_cylinder ?_ ?_ (freq_nn T) (freq_le T)
  · intro i j
    let e := Equiv.equivCongr (Equiv.swap i j) (Equiv.refl A)
    refine ⟨e,fun w k => ?_⟩
    change w k ∈ T ↔ w ((Equiv.swap i j).symm (Equiv.swap i j k)) ∈ T
    rw [Equiv.symm_apply_apply]
  intro e
  rw [Fintype.card_congr e,scale_freq]
  exact mark_mass T e

lemma copy_labels (a : R ≃ A) :
    Labels (plain (Equiv.Perm A)) (fun e x => e (a x)) := by
  intro T
  refine plain_cylinder ?_ ?_ (freq_nn T) (freq_le T)
  · intro i j
    let b := (a.symm.trans (Equiv.swap i j)).trans a
    let e := Equiv.equivCongr b (Equiv.refl A)
    refine ⟨e,fun w k => ?_⟩
    have v : b (a k) = a (Equiv.swap i j k) := by simp only [b,Equiv.trans_apply,Equiv.symm_apply_apply]
    change w (a k) ∈ T ↔ w (b.symm (a (Equiv.swap i j k))) ∈ T
    rw [←v,b.symm_apply_apply]
  intro e
  rw [Fintype.card_congr a,scale_freq]
  exact mark_mass T (a.trans e)

lemma Labels.relabel (e : A ≃ D) {f : Ω → R → A} (h : Labels μ f) :
    Labels μ (fun o x => e (f o x)) := by
  intro T
  have u : tagged T (fun o x => e (f o x)) = tagged (T.map e.symm.toEmbedding) f := by
    funext o x
    simp only [tagged,mem_map,Equiv.toEmbedding_apply]
    exact propext ⟨fun hx => ⟨e (f o x),hx,e.symm_apply_apply _⟩,by
      rintro ⟨y,b,c⟩
      rw [←c,e.apply_symm_apply]
      exact b⟩
  rw [u,show freq T = freq (T.map e.symm.toEmbedding) by
    unfold freq;rw [card_map,Fintype.card_congr e]]
  exact h _

end
end Furedi.Concentration
