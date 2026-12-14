import NCNegative

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

variable {L R : Type} {E : L → R → Prop}

namespace Place
variable {f g : Place E} {y : R} {i j : L}

def translate (f : Place E) (d : Equiv.Perm L) (b : Equiv.Perm R)
    (h : ∀ i j,E (d i) (b j) ↔ E i j) : Place E :=
  ⟨fun i => b (f (d.symm i)),b.injective.comp (f.inj.comp d.symm.injective),
   fun i => by simpa only [Equiv.apply_symm_apply] using
    (h (d.symm i) _).mpr (f.valid (d.symm i))⟩

def movement (d : Equiv.Perm L) (b : Equiv.Perm R)
    (h : ∀ i j,E (d i) (b j) ↔ E i j) : Equiv.Perm (Place E) where
  toFun f := f.translate d b h
  invFun f := f.translate d.symm b.symm (fun i j => by
    simpa only [Equiv.apply_symm_apply] using (h (d.symm i) (b.symm j)).symm)
  left_inv f := by
    ext i
    change b.symm (b (f (d.symm (d i)))) = f i
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  right_inv f := by
    ext i
    change b (b.symm (f (d (d.symm i)))) = f i
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma move_hits (d : Equiv.Perm L) (b : Equiv.Perm R)
    (h : ∀ i j,E (d i) (b j) ↔ E i j) : (movement d b h f).hits (b y) ↔ f.hits y := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨d.symm i,b.injective e⟩
  rintro ⟨i,e⟩
  exact ⟨d i,show b (f (d.symm (d i))) = b y by rw [Equiv.symm_apply_apply,e]⟩

variable [Fintype L] [Fintype R] [Nonempty (Place E)]

lemma same_prob {x : R} (d : Equiv.Perm L) (b : Equiv.Perm R)
    (h : ∀ i j,E (d i) (b j) ↔ E i j) (e : b y=x) :
    (plain (Place E)).prob (fun a => a.hits y) =
      (plain (Place E)).prob (fun a => a.hits x) := by
  subst x
  unfold Law.prob Law.avg
  refine Fintype.sum_equiv (movement d b h) _ _ (fun a => ?_)
  simp only [plain,move_hits]

omit [Fintype R] [Nonempty (Place E)] in
lemma count_hits {U : Finset R} (subset : ∀ i j,E i j → j ∈ U) (f : Place E) :
    ∑ i∈U,indicator (f.hits i) = (Fintype.card L:ℝ) := by
  have h : U.filter f.hits = univ.image f.val := by
    ext i
    simp only [mem_filter,mem_image,mem_univ,true_and]
    refine ⟨fun q => q.2,fun q => ⟨?_,q⟩⟩
    obtain ⟨a,rfl⟩ := q
    exact subset _ _ (f.valid a)
  unfold indicator
  rw [←sum_filter,h,sum_const,card_image_of_injective _ f.inj,card_univ,nsmul_eq_mul,mul_one]

lemma equal_law {U : Finset R} (subset : ∀ i j,E i j → j ∈ U)
    (symm : ∀ a∈U,∀ b∈U,∃ d : Equiv.Perm L,∃ σ : Equiv.Perm R,
      (∀ i j,E (d i) (σ j) ↔ E i j) ∧ σ a=b) (y) (hy : y∈U) :
    (plain (Place E)).prob (fun a => a.hits y) = (Fintype.card L:ℝ) / U.card := by
  let law := plain (Place E)
  have const (i) (m : i∈U) :
      law.prob (fun a => a.hits i) = law.prob (fun a => a.hits y) := by
    obtain ⟨d,b,h,e⟩ := symm i m y hy
    exact same_prob d b h e
  have total : (∑ i∈U,law.prob (fun a => a.hits i)) = (Fintype.card L:ℝ) := by
    change ∑ i∈U,law.avg (fun a => indicator (a.hits i)) = _
    rw [←finite_sum law U (fun i a => indicator (a.hits i))]
    simp_rw [count_hits subset,Law.avg_const]
  rw [sum_congr rfl const,sum_const,nsmul_eq_mul] at total
  rw [mul_comm] at total
  exact (eq_div_iff (Nat.cast_pos.mpr (card_pos.mpr ⟨y,hy⟩) : (0:ℝ)<U.card).ne').mpr total

lemma symmetric {U : Finset R} (subset : ∀ i j,E i j → j ∈ U)
    (symm : ∀ a∈U,∀ b∈U,∃ d : Equiv.Perm L,∃ σ : Equiv.Perm R,
      (∀ i j,E (d i) (σ j) ↔ E i j) ∧ σ a=b) :
    Cylinder (plain (Place E)) hits U ((Fintype.card L:ℝ) / U.card) := by
  apply negative (by positivity) _ (equal_law subset symm)
  have a : Place E := Classical.choice inferInstance
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  have le := Fintype.card_le_of_injective (fun i => (⟨a i,subset _ _ (a.valid i)⟩ : ↥U))
    (fun i j e => a.inj (congrArg Subtype.val e))
  rw [Fintype.card_coe] at le
  exact_mod_cast le

end Place

end
end Furedi.Concentration
