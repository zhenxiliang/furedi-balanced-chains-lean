import RWSweep
import RWPacked

/-!
# Recovering the source strip and the volume coordinate

This proves separation of all the newly cut pieces from separation of
the original heads and strips. Along a strip, the depth determines the
integer volume coordinate, which in turn determines the demand and its
side of the cut.
-/
namespace Furedi.Outer.Rewire.Sweep
open Finset
open scoped Classical
noncomputable section

variable {R J S : Type} {b : R → ℕ} {q : ℕ} [Fintype J] [Fintype S]
    (D : Sweep b q J S) {j k : J} {u v : Part} {d : ℕ}

def coord (s : S) (d : ℕ) := (D.strip s).coord (D.stock.start s) d

lemma trace (hu : u ≠ .head) (h : (D.cuts.run j u).Contains d) :
    ∃ s, (D.cuts.run j u).rod = (D.strip s).rod ∧ (D.strip s).Contains d ∧
      D.jobs.Holds j (D.coord s d) ∧
      ((u = .front ∧ D.coord s d < D.jobs.start j + D.p j) ∨
       (u = .back ∧ D.jobs.start j + D.p j ≤ D.coord s d)) := by
  cases u with
  | head => exact (hu rfl).elim
  | front =>
    change (D.front j).Contains d at h
    have hn : 0 < D.need j := by
      have := D.p_le j
      unfold Run.Contains at h
      rw [D.front_len] at h
      omega
    refine ⟨D.beginBin j hn,?_,?_⟩
    · change (D.front j).rod = _
      rw [front,dif_pos hn]
      rfl
    rw [front,dif_pos hn] at h
    obtain ⟨hs,h₀,h₁⟩ := Run.slice_contains h
    exact ⟨hs,⟨h₀,lt_of_lt_of_le h₁ (Nat.add_le_add_left (D.p_le j) _)⟩,
      Or.inl ⟨rfl,h₁⟩⟩
  | back =>
    change (D.back j).Contains d at h
    have hn : 0 < D.rest j := by
      unfold Run.Contains at h
      rw [D.back_len] at h
      omega
    refine ⟨D.endBin j hn,?_,?_⟩
    · change (D.back j).rod = _
      rw [back,dif_pos hn]
      rfl
    rw [back,dif_pos hn] at h
    obtain ⟨hs,h₀,h₁⟩ := Run.slice_contains h
    rw [Nat.add_assoc,D.add_rest] at h₁
    exact ⟨hs,⟨(Nat.le_add_right _ _).trans h₀,h₁⟩,Or.inr ⟨rfl,h₀⟩⟩

def raw : J ⊕ S → Run b q := Sum.elim D.head D.strip

/-- A raw packing consists of the local heads and the *uncut* strips.
It can include separate one-piece supplies for exceptional demands. -/
def Separated : Prop :=
  ∀ i k, (D.raw i).rod = (D.raw k).rod →
    ∀ d, (D.raw i).Contains d → (D.raw k).Contains d → i = k

variable {D}

lemma Separated.head_only (sep : D.Separated)
    (e : (D.head j).rod = (D.cuts.run k v).rod)
    (h : (D.head j).Contains d) (h' : (D.cuts.run k v).Contains d) :
    j = k ∧ Part.head = v := by
  by_cases hv : v = .head
  · subst v
    exact ⟨Sum.inl.inj (sep (.inl j) (.inl k) e d h h'),rfl⟩
  obtain ⟨s,r,hs,_⟩ := D.trace hv h'
  cases sep (.inl j) (.inr s) (e.trans r) d h hs

lemma Separated.separate (sep : D.Separated)
    (e : (D.cuts.run j u).rod = (D.cuts.run k v).rod)
    (h : (D.cuts.run j u).Contains d) (h' : (D.cuts.run k v).Contains d) :
    j = k ∧ u = v := by
  by_cases hu : u = .head
  · subst u
    exact sep.head_only e h h'
  by_cases hv : v = .head
  · subst v
    obtain ⟨e₁,e₂⟩ := sep.head_only (j := k) (k := j) (v := u) e.symm h' h
    exact ⟨e₁.symm,e₂.symm⟩
  obtain ⟨s,r,hs,hj,hp⟩ := D.trace hu h
  obtain ⟨t,r',ht,hk,hp'⟩ := D.trace hv h'
  have eq : s = t := Sum.inr.inj (sep (.inr s) (.inr t)
    (r.symm.trans (e.trans r')) d hs ht)
  subst t
  obtain rfl := D.jobs.unique hj hk
  refine ⟨rfl,?_⟩
  rcases hp with ⟨rfl,hp⟩|⟨rfl,hp⟩ <;> rcases hp' with ⟨rfl,hp'⟩|⟨rfl,hp'⟩
  · rfl
  · omega
  · omega
  rfl

lemma Separated.packed [Fintype R] (sep : D.Separated)
    (volume : (∑ j, (D.head j).len) + (∑ s, (D.strip s).len) =
      ∑ i, (q + 1 - b i)) : D.cuts.Packed := by
  refine ⟨fun _ _ _ _ e _ hu hv => sep.separate e hu hv,?_⟩
  simp only [D.length,sum_add_distrib,D.balance,volume]

lemma of_raw [Fintype R] (packed : (Cuts.simple D.raw).Packed) : D.cuts.Packed := by
  have sep : D.Separated := by
    intro i k e d hi hk
    exact (packed.separate i k .head .head e d hi hk).1
  apply sep.packed
  have h := packed.volume
  simp only [Cuts.simple_len,Fintype.sum_sum_type,raw,Sum.elim_inl,Sum.elim_inr] at h
  exact h

end
end Furedi.Outer.Rewire.Sweep
