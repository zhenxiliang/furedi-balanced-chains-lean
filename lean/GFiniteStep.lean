import GFiniteBlock

/-!
# A local test for the support of the transportation table

Colour zero marks a break. All positive colours describe real vertices.
Prefix length bounds are given by arbitrary functions of the colour.
-/
open BooleanExtensions Furedi.Breaks
namespace Furedi.Transport
namespace Block

def allowed (g : List ℕ) (k : ℕ) (lo hi : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, 0 => false
  | 0, j+1 => cmp g j j && decide (lo j ≤ 1) && decide (1 ≤ hi j)
  | i+1, 0 => cmp g i i && decide (k ≤ lo i) && decide (hi i ≤ k+1)
  | i+1, j+1 => cmp g i j && (i != j) && decide (lo j ≤ lo i + 1) && decide (hi i + 1 ≤ hi j)

noncomputable section
variable {g : List ℕ} {k m : ℕ} {lo hi : ℕ → ℕ}

def code (g : List ℕ) (m : ℕ) : Aug g.sum m → ℕ
  | .inl x => color g x + 1
  | .inr _ => 0

lemma inventory_code (g : List ℕ) (m b : ℕ) :
    ∑ x, b ^ code g m x = inventory g b * b + m := by
  rw [Fintype.sum_sum_type,← inventory_eq,Finset.sum_mul]
  simp [code,pow_succ]

lemma symm_step (g : List ℕ) (k m : ℕ) (lo hi : ℕ → ℕ)
    (e : Cube g.sum ≃o Cube g.sum) (s : Equiv.Perm (Fin m))
    (he : ∀ x, color g (e x) = color g x) :
    let f := e.toEquiv.sumCongr s
    (∀ z, code g m (f z) = code g m z) ∧
    (∀ u v, Step k (lo ∘ color g) (hi ∘ color g) (f u) (f v) ↔
       Step k (lo ∘ color g) (hi ∘ color g) u v) := by
  dsimp only
  constructor
  · rintro (x|i) <;> simp [code,he]
  · rintro (x|i) (y|j) <;> simp [Step,he]
    exact fun _ _ => e.lt_iff_lt

lemma symmetric (g : List ℕ) (k m : ℕ) (lo hi : ℕ → ℕ) :
    SymmetricCells (code g m) (Step k (lo ∘ color g) (hi ∘ color g)) := by
  rintro (x|i) (y|j) h
  · obtain ⟨e,he,hc⟩ := orbit g x y (by simpa [code] using h)
    exact ⟨e.toEquiv.sumCongr (Equiv.refl _),congrArg Sum.inl he,
      symm_step g k m lo hi e (Equiv.refl _) hc⟩
  · simp [code] at h
  · simp [code] at h
  · let s := Equiv.swap i j
    exact ⟨(Equiv.refl _).sumCongr s,congrArg Sum.inr (Equiv.swap_apply_left i j),
      symm_step g k m lo hi (OrderIso.refl _) s (fun _ => rfl)⟩

lemma feasible (hm : 0 < m) {i j : ℕ} (h : allowed g k lo hi i j = true) :
    ∃ x y, code g m x = i ∧ code g m y = j ∧ Step k (lo ∘ color g) (hi ∘ color g) x y := by
  cases i <;> cases j <;>
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  · contradiction
  · obtain ⟨x,_,hx,_,_⟩ := realize h.1.1
    exact ⟨.inr ⟨0,hm⟩,.inl x,rfl,by simp [code,hx],by simpa [Step,hx] using And.intro h.1.2 h.2⟩
  · obtain ⟨x,_,hx,_,_⟩ := realize h.1.1
    exact ⟨.inl x,.inr ⟨0,hm⟩,by simp [code,hx],rfl,by simpa [Step,hx] using And.intro h.1.2 h.2⟩
  · obtain ⟨x,y,hx,hy,hxy⟩ := realize h.1.1.1
    have hne : x ≠ y := fun e => h.1.1.2 (hx.symm.trans ((congrArg (color g) e).trans hy))
    exact ⟨.inl x,.inl y,by simp [code,hx],by simp [code,hy],
      lt_of_le_of_ne hxy hne,by simpa [Function.comp,hx,hy] using And.intro h.1.2 h.2⟩

/-- Arbitrary dimension, any coordinate blocks and any positive row count. -/
theorem partition {β : Type} {A : Finset β} {f d w : β → ℕ}
    (hm : 0 < m) (hk : k = 2^g.sum / m)
    (hf : Marginal (code g m) A f w) (hd : Marginal (code g m) A d w)
    (h : ∀ a ∈ A, allowed g k lo hi (f a) (d a) = true) :
    Partitions g.sum m (quota (2^g.sum) m) := by
  obtain ⟨p,hp⟩ := lift (symmetric g k m lo hi) hf hd (fun a ha => feasible hm (h a ha))
  let R : Tour g.sum m k := ⟨lo ∘ color g,hi ∘ color g,p,hp⟩
  exact R.partition.reorder hm hk R.bounds

end
end Block
end Furedi.Transport
