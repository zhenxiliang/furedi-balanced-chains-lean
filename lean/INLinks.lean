import INDefs

/-!
# Reading shadow matchings as the links of the inner band

At the first input rank q, both the full rank and the extras represent
new labels. At later ranks only the extras do so. The full rank now
carries the already started chains.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Inner

variable {n q h m u r : ℕ} {A ι : Type*} {τ : A → ℕ} {rep : A → Cube n}
    {top : ↥(lev n q) ↪ A} {P : Pairs ι A} {long : Bool}
set_option maxHeartbeats 800000

def Valid (q : ℕ) (τ : A → ℕ) (u : ℕ) : Cube n ⊕ A → Prop :=
  Sum.elim (fun x => q < u ∧ x.card = u) (fun a => τ a + q = u)

def origin (rep : A → Cube n) : Cube n ⊕ A → Cube n := Sum.elim id rep

structure Link (q : ℕ) (τ : A → ℕ) (rep : A → Cube n) (u : ℕ)
    (f : Cube n ⊕ A → Cube n) : Prop where
  next : ∀ a, Valid q τ u a → (f a).card = u+1 ∧ origin rep a ⊆ f a
  inj : ∀ a b, Valid q τ u a → Valid q τ u b → f a = f b → a = b
  onto : ∀ y, y.card = u+1 → ∃ a, Valid q τ u a ∧ f a = y

structure Ladder (q m : ℕ) (τ : A → ℕ) (rep : A → Cube n) where
  step : ℕ → Cube n ⊕ A → Cube n
  good : ∀ u ∈ Ico q m, Link q τ rep u (step u)

variable [Fintype A]

@[simp] lemma mem_extra {a : A} :
    a ∈ extra τ top u ↔ τ a + q = u ∧ a ∉ univ.image top := by simp [extra]

lemma extra_not_top (z : ↥(lev n q)) (a : ↥(extra τ top u)) :
    top z ≠ a.val := fun e =>
  (mem_extra.mp a.property).2 (mem_image.mpr ⟨z,mem_univ _,e⟩)

lemma extra_later (htop : ∀ z, τ (top z) = 0) (hu : q < u) (a : A)
    (ha : τ a + q = u) : a ∈ extra τ top u := by
  rw [mem_extra]
  refine ⟨ha,?_⟩
  intro h
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  rw [htop] at ha
  omega

private lemma identify (htop : ∀ z, τ (top z) = 0) (hrep : ∀ z, rep (top z) = z.val)
    (hu : q ≤ u) :
    ∃ g : (↥(lev n u) ⊕ ↥(extra τ top u)) → Cube n ⊕ A,
      Function.Injective g ∧
      (∀ a, Valid q τ u (g a)) ∧
      (∀ a, Valid q τ u a → ∃ b, g b = a) ∧
      ∀ a, origin rep (g a) = ExactFlow.sources u (fun i : ↥(extra τ top u) => rep i.val) a := by
  rcases eq_or_lt_of_le hu with rfl|hu
  · let g : (↥(lev n q) ⊕ ↥(extra τ top q)) → Cube n ⊕ A :=
      Sum.elim (fun z => Sum.inr (top z)) (fun i => Sum.inr i.val)
    refine ⟨g,?_,?_,?_,?_⟩
    · rintro (z|a) (w|b) e
      · exact congrArg Sum.inl (top.injective (Sum.inr.inj e))
      · exact (extra_not_top z b (Sum.inr.inj e)).elim
      · exact (extra_not_top w a (Sum.inr.inj e).symm).elim
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj e))
    · rintro (z|a)
      · change τ (top z) + q = q
        rw [htop,zero_add]
      exact (mem_extra.mp a.property).1
    · rintro (x|a) ha
      · exact (lt_irrefl _ (show q < q ∧ x.card = q from ha).1).elim
      by_cases h : a ∈ univ.image top
      · obtain ⟨z,_,rfl⟩ := mem_image.mp h
        exact ⟨.inl z,rfl⟩
      exact ⟨.inr ⟨a,mem_extra.mpr ⟨ha,h⟩⟩,rfl⟩
    · rintro (z|a)
      · exact hrep z
      rfl
  · let g : (↥(lev n u) ⊕ ↥(extra τ top u)) → Cube n ⊕ A :=
      Sum.elim (fun z => Sum.inl z.val) (fun i => Sum.inr i.val)
    refine ⟨g,?_,?_,?_,?_⟩
    · rintro (z|a) (w|b) e
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj e))
      · cases e
      · cases e
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj e))
    · rintro (z|a)
      · exact ⟨hu,in_lev.mp z.property⟩
      exact (mem_extra.mp a.property).1
    · rintro (x|a) ha
      · exact ⟨.inl ⟨x,in_lev.mpr (show q < u ∧ x.card = u from ha).2⟩,rfl⟩
      exact ⟨.inr ⟨a,extra_later htop hu a ha⟩,rfl⟩
    · rintro (_|_) <;> rfl

lemma Step.link (htop : ∀ z, τ (top z) = 0) (hrep : ∀ z, rep (top z) = z.val)
    (hu : q ≤ u) (s : Step τ rep top u) :
    ∃ f, Link q τ rep u f := by
  obtain ⟨g,hg,hv,hs,he⟩ := identify htop hrep hu
  obtain ⟨f,hf⟩ := s
  let L (p : Cube n ⊕ A) := if h : ∃ a, g a = p then (f h.choose).val else ∅
  have e (a) : L (g a) = (f a).val := by
    have h : ∃ b, g b = g a := ⟨a,rfl⟩
    rw [show L (g a) = _ from dif_pos h,hg h.choose_spec]
  refine ⟨L,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,rfl⟩ := hs p hp
    rw [e,he]
    exact ⟨in_lev.mp (f a).property,hf a⟩
  · intro p q hp hq eq
    obtain ⟨a,rfl⟩ := hs p hp
    obtain ⟨b,rfl⟩ := hs q hq
    rw [e,e] at eq
    exact congrArg g (f.injective (Subtype.ext eq))
  · intro y hy
    obtain ⟨a,ha⟩ := f.surjective ⟨y,in_lev.mpr hy⟩
    exact ⟨g a,hv a,by rw [e,ha]⟩

lemma make_ladder (htop : ∀ z, τ (top z) = 0) (hrep : ∀ z, rep (top z) = z.val)
    (steps : ∀ u ∈ Ico q m, Step τ rep top u) :
    Nonempty (Ladder q m τ rep) := by
  have h (u) (hu : u ∈ Ico q m) :=
    (steps u hu).link htop hrep (mem_Ico.mp hu).1
  let f (u) := if hu : u ∈ Ico q m then (h u hu).choose else fun _ => ∅
  refine ⟨⟨f,?_⟩⟩
  intro u hu
  dsimp only [f]
  rw [dif_pos hu]
  exact (h u hu).choose_spec

end Furedi.Inner
