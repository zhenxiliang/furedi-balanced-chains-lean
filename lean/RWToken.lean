import RWDefs

/-!
# Local allocation on an entire reconnected word

Swapping the ownership of the middle vertex changes a single cut point.
It is irrelevant whether this cut is inside a run or across a splice.
The representative stays the old first vertex, even for the second label.
-/
namespace Furedi.Outer.Rewire.Token
open scoped Classical
noncomputable section

variable {A ι X : Type} {P : Inner.Pairs ι A} {t : Token ι A} {τ : A → ℕ}
    {long : Bool} {θ : ι → Bool} {a c : A} {w : List X} {x : X}

/-- The left label takes the prefix. In a swap the index of the
shared vertex, counted from zero, is exactly the type of the left label. -/
def alloc (t : Token ι A) (τ : A → ℕ) (P : Inner.Pairs ι A)
    (long : Bool) (θ : ι → Bool) (w : List X) (a : A) : List X :=
  match t with
  | .one _ => w
  | .two u _ =>
    let k := τ u + if long then 1 else 0
    if a = u then w.take k else w.drop k
  | .swap i =>
    let k := τ (P.left i) + if θ i then 1 else 0
    if a = P.left i then w.take k else w.drop k

lemma subset : t.alloc τ P long θ w a ⊆ w := by
  cases t with
  | one _ => exact List.Subset.refl _
  | two u _ =>
    simp only [alloc]
    split
    · exact List.take_subset _ _
    exact List.drop_subset _ _
  | swap i =>
    simp only [alloc]
    split
    · exact List.take_subset _ _
    exact List.drop_subset _ _

lemma nodup (hw : w.Nodup) : (t.alloc τ P long θ w a).Nodup := by
  cases t <;> simp only [alloc]
  · exact hw
  · split
    · exact hw.take
    exact hw.drop
  split
  · exact hw.take
  exact hw.drop

private lemma cut_cover (k : ℕ) (hx : x ∈ w) : x ∈ w.take k ∨ x ∈ w.drop k := by
  rw [← List.mem_append,List.take_append_drop]
  exact hx

lemma cover (ht : t.Valid P) (τ : A → ℕ) (long : Bool) (θ : ι → Bool)
    (hx : x ∈ w) : ∃ a, t.Uses P a ∧ x ∈ t.alloc τ P long θ w a := by
  cases t with
  | one u => exact ⟨u,rfl,hx⟩
  | two u v =>
    have hv : v ≠ u := Ne.symm ht.2.2
    rcases cut_cover (τ u + if long then 1 else 0) hx with h|h
    · exact ⟨u,Or.inl rfl,by simpa only [alloc,if_true] using h⟩
    exact ⟨v,Or.inr rfl,by simpa only [alloc,if_neg hv] using h⟩
  | swap i =>
    have hv : P.right i ≠ P.left i := Ne.symm (P.disjoint i i)
    rcases cut_cover (τ (P.left i) + if θ i then 1 else 0) hx with h|h
    · exact ⟨P.left i,Or.inl rfl,by simpa only [alloc,if_true] using h⟩
    exact ⟨P.right i,Or.inr rfl,by simpa only [alloc,if_neg hv] using h⟩

private lemma cut_unique {u v : A} (hne : u ≠ v) (k : ℕ) (hw : w.Nodup)
    (ha : a = u ∨ a = v) (hc : c = u ∨ c = v)
    (hx : x ∈ if a = u then w.take k else w.drop k)
    (hy : x ∈ if c = u then w.take k else w.drop k) : a = c := by
  have hd : (w.take k).Disjoint (w.drop k) :=
    (List.nodup_append.mp (by rw [List.take_append_drop]; exact hw)).2.2
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
  · rfl
  · rw [if_pos rfl] at hx
    rw [if_neg hne.symm] at hy
    exact (hd hx hy).elim
  · rw [if_neg hne.symm] at hx
    rw [if_pos rfl] at hy
    exact (hd hy hx).elim
  rfl

lemma unique (ht : t.Valid P) (hw : w.Nodup)
    (ha : t.Uses P a) (hc : t.Uses P c)
    (hx : x ∈ t.alloc τ P long θ w a) (hy : x ∈ t.alloc τ P long θ w c) : a = c := by
  cases t with
  | one u => exact Eq.trans ha (Eq.symm hc)
  | two u v =>
    exact cut_unique (u := u) (v := v) ht.2.2
      (τ u + if long then 1 else 0) hw ha hc hx hy
  | swap i =>
    exact cut_unique (P.disjoint i i)
      (τ (P.left i) + if θ i then 1 else 0) hw ha hc hx hy

lemma of_left (ht : t.Valid P) (i : ι) (ha : t.Uses P (P.left i)) : t = .swap i := by
  cases t with
  | one u => exact (ht ⟨i,Or.inl ha⟩).elim
  | two u v =>
    rcases ha with h|h
    · exact (ht.1 ⟨i,Or.inl h⟩).elim
    exact (ht.2.1 ⟨i,Or.inl h⟩).elim
  | swap j =>
    rcases ha with h|h
    · rw [P.left.injective h]
    exact (P.disjoint i j h).elim

lemma of_right (ht : t.Valid P) (i : ι) (ha : t.Uses P (P.right i)) : t = .swap i := by
  cases t with
  | one u => exact (ht ⟨i,Or.inr ha⟩).elim
  | two u v =>
    rcases ha with h|h
    · exact (ht.1 ⟨i,Or.inr h⟩).elim
    exact (ht.2.1 ⟨i,Or.inr h⟩).elim
  | swap j =>
    rcases ha with h|h
    · exact (P.disjoint j i h.symm).elim
    rw [P.right.injective h]

lemma left_size (ht : t.Valid P) (i : ι) (ha : t.Uses P (P.left i))
    (hw : w.length = t.len τ P long) (θ : ι → Bool) :
    (t.alloc τ P long θ w (P.left i)).length = τ (P.left i) + if θ i then 1 else 0 := by
  rw [of_left ht i ha] at hw ⊢
  simp only [alloc,if_true,List.length_take,hw,len]
  split <;> omega

lemma right_size (ht : t.Valid P) (i : ι) (ha : t.Uses P (P.right i))
    (hw : w.length = t.len τ P long) (θ : ι → Bool) :
    (t.alloc τ P long θ w (P.right i)).length = τ (P.right i) + if θ i then 0 else 1 := by
  rw [of_right ht i ha] at hw ⊢
  simp only [alloc,if_neg (P.disjoint i i).symm,List.length_drop,hw,len]
  split <;> omega

lemma fixed_size (ht : t.Valid P) (ha : t.Uses P a) (hf : ¬ P.Paired a)
    (hw : w.length = t.len τ P long) (θ : ι → Bool) :
    (t.alloc τ P long θ w a).length = τ a + if long then 1 else 0 := by
  cases t with
  | one u =>
    change a = u at ha
    subst a
    exact hw
  | two u v =>
    have hv : v ≠ u := Ne.symm ht.2.2
    rcases ha with rfl|rfl
    · simp only [alloc,if_true,List.length_take,hw,len]
      omega
    simp only [alloc,if_neg hv,List.length_drop,hw,len]
    omega
  | swap i =>
    rcases ha with h|h
    · exact (hf ⟨i,Or.inl h.symm⟩).elim
    exact (hf ⟨i,Or.inr h.symm⟩).elim

end
end Furedi.Outer.Rewire.Token
