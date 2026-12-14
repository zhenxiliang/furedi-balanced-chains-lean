import NCFuse

namespace Furedi.Concentration
open Finset BooleanExtensions TestRounding Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {Z : Ω → α → Prop} {s T : Finset α} {p t x y δ : ℝ} {n u a b r i j k : ℕ}

variable {R D A L : Type} [Fintype R] [Fintype D] [Fintype L] [Fintype A]

variable {E : L → R → Prop}

def splitter (f : Place E) (s : Fintype.card R = Fintype.card L + Fintype.card D) :
    R ≃ L ⊕ D :=
  let m : L ≃ {y // f.hits y} := Equiv.ofInjective f.val f.inj
  let c : Fintype.card {y // ¬f.hits y} = Fintype.card D := by
    rw [Fintype.card_subtype_compl,←Fintype.card_congr m,s,Nat.add_sub_cancel_left]
  (Equiv.sumCompl f.hits).symm.trans (Equiv.sumCongr m.symm (Fintype.equivOfCardEq c))

lemma split_apply (f : Place E) (s : Fintype.card R = Fintype.card L + Fintype.card D)
    (i : L) : splitter f s (f i) = .inl i := by
  apply (splitter f s).symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

lemma split_mass (f : Place E) (s : Fintype.card R = Fintype.card L + Fintype.card D)
    (x : R) (a b : ℝ) :
    Sum.elim (fun _ => a) (fun _ => b) (splitter f s x) =
      if f.hits x then a else b := by
  split
  · next h =>
    obtain ⟨i,rfl⟩ := h
    rw [split_apply];rfl
  next h =>
    cases e : splitter f s x with
    | inr _ => rfl
    | inl i => exact (h ⟨i,(splitter f s).injective ((split_apply f s i).trans e.symm)⟩).elim

def spread (μ : Law Ω) (E : L → R → Prop) [Nonempty (Place E)] (D : Type) [Fintype D] :=
  together (plain (Place E)) (together μ (plain (Equiv.Perm D)))

def nextLabel (f : Ω → L → A) (E : L → R → Prop)
    (s : Fintype.card R = Fintype.card L + Fintype.card D)
    (o : Place E × Ω × Equiv.Perm D) := combo f (splitter o.1 s) o.2

lemma advance [Nonempty R] [Nonempty (Place E)] {f : Ω → L → A}
    (h : Labels μ f) (e : A ≃ L) (s : Fintype.card R = Fintype.card L + Fintype.card D)
    (c : Cylinder (plain (Place E)) Place.hits univ
      ((Fintype.card L:ℝ)/Fintype.card R)) :
    Labels (spread μ E D) (nextLabel f E s) := by
  letI : Nonempty (A ⊕ D) :=
    ⟨(Equiv.sumCongr e.symm (Equiv.refl D)) ((splitter
        (Classical.choice (inferInstance : Nonempty (Place E))) s) (Classical.choice inferInstance))⟩
  let W := nextLabel f E s
  have upper (T : Finset (A ⊕ D)) (U : Finset R) :
      (spread μ E D).prob (allHit (tagged T W) U) ≤ (freq T)^U.card := by
    rw [spread,together_prob]
    have b := affix c (subset_univ U) (freq_nn T.toLeft) (freq_nn T.toRight)
    rw [combo_mean (splitter (Classical.choice (inferInstance : Nonempty (Place E))) s) e T] at b
    refine le_trans (Law.avg_le _ ?_) b
    intro g
    refine (product_bound h (splitter g s) T U).trans_eq ?_
    exact prod_congr rfl (fun x _ => split_mass _ _ _ _ _)
  intro T
  refine ⟨freq_nn T,freq_le T,fun U _ => upper _ _,?_⟩
  intro U _
  have a : noneHit (tagged T W) U = allHit (tagged Tᶜ W) U := by
    funext o
    simp only [noneHit,allHit,tagged,mem_compl]
  rw [a,←freq_compl]
  exact upper Tᶜ U

end
end Furedi.Concentration
