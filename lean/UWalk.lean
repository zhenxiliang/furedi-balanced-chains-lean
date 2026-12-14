import FRouted

/-! Follow each root along its full-slot links and then along the inverse
of the joint matching. The last step is present exactly at long roots. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Routed
variable [Target]

variable {n k d e : ℕ}
variable (R : Routed n k)

abbrev Root := ↥(R.cell 0)

def ends := R.cell (k-1) ∪ R.cell k

def Has (x : Cube n) := ∃ y ∈ R.ends, R.pred y = x

def child (x : Cube n) : Cube n :=
  if h : R.Has x then Classical.choose h else x

def walk (x : R.Root) : ℕ → Cube n
  | 0 => x
  | d+1 => if d+1 < k-1 then R.link d (walk x d) else R.child (walk x d)

def Long (x : R.Root) := R.Has (R.walk x (k-1))

def len (x : R.Root) := k + if R.Long x then 1 else 0

variable {R} {x y : R.Root} {z : Cube n}

lemma len_bounds (x : R.Root) : k ≤ R.len x ∧ R.len x ≤ k+1 := by
  unfold len
  split <;> omega

lemma long_iff (x : R.Root) : R.Long x ↔ k < R.len x := by
  unfold len
  split <;> simp_all

lemma child_spec (h : R.Has z) : R.child z ∈ R.ends ∧ R.pred (R.child z) = z := by
  rw [child,dif_pos h]
  exact Classical.choose_spec h

lemma child_eq (hz : z ∈ R.ends) : R.child (R.pred z) = z := by
  obtain ⟨h1,h2⟩ := child_spec (show R.Has (R.pred z) from ⟨z,hz,rfl⟩)
  exact R.separate h1 hz h2

lemma disjoint_end (hd : d < k-1) (h : z ∈ R.cell d) : z ∉ R.ends := by
  intro hz
  rcases mem_union.mp hz with h1|h2
  · have he := R.unique d (k-1) (by omega) (by omega) z h h1
    omega
  · have he := R.unique d k (by omega) le_rfl z h h2
    omega

lemma pred_mem (hz : z ∈ R.ends) : R.pred z ∈ R.cell (k-2) ∨ R.pred z ∈ R.cell (k-1) := by
  rcases mem_union.mp hz with h|h
  · exact Or.inl (R.low _ h)
  · exact mem_union.mp (R.high _ h)

lemma walk_full (x : R.Root) (hd : d < k-1) : R.walk x d ∈ R.cell d := by
  induction d with
  | zero => rw [walk]; exact x.property
  | succ d ih =>
    rw [walk,if_pos hd]
    exact (R.next d hd _ (ih (by omega))).1

lemma walk_tail (hk : 2 ≤ k) (hd : k-1 ≤ d+1) (h : d+1 < R.len x) :
    R.walk x (d+1) ∈ R.ends ∧ R.pred (R.walk x (d+1)) = R.walk x d := by
  rw [walk,if_neg (by omega : ¬d+1 < k-1)]
  apply child_spec
  have hl := (len_bounds x).2
  rcases lt_or_ge (d+1) k with h1|h1
  · rw [show d=k-2 by omega]
    exact R.pay _ (walk_full x (by omega : k-2 < k-1))
  · rw [show d=k-1 by omega]
    exact (long_iff x).mpr (by omega)

lemma walk_first (hk : 2 ≤ k) (x : R.Root) :
    R.walk x (k-1) ∈ R.ends ∧ R.pred (R.walk x (k-1)) = R.walk x (k-2) := by
  have ht := walk_tail (x:=x) (d:=k-2) hk (by omega) (by have := len_bounds x; omega)
  rwa [show k-2+1=k-1 by omega] at ht

lemma walk_last (hk : 2 ≤ k) (h : R.Long x) :
    R.walk x k ∈ R.ends ∧ R.pred (R.walk x k) = R.walk x (k-1) := by
  have ht := walk_tail (x:=x) (d:=k-1) hk (by omega) (by have := (long_iff x).mp h; omega)
  rwa [show k-1+1=k by omega] at ht

lemma walk_end (hk : 2 ≤ k) (hd : k-1 ≤ d) (h : d < R.len x) : R.walk x d ∈ R.ends := by
  have := (len_bounds x).2
  rcases (show d=k-1 ∨ d=k by omega) with e|e
  · subst d; exact (walk_first hk x).1
  · subst d; exact (walk_last hk ((long_iff x).mpr h)).1

lemma walk_step (hk : 2 ≤ k) (h : d+1 < R.len x) : R.walk x d < R.walk x (d+1) := by
  by_cases hd : d+1 < k-1
  · rw [walk,if_pos hd]
    exact (R.next d hd _ (walk_full x (by omega))).2
  obtain ⟨h1,h2⟩ := walk_tail hk (by omega) h
  have hs := R.strict _ h1
  rwa [h2] at hs

lemma walk_strict (hk : 2 ≤ k) (hde : d < e) (he : e < R.len x) : R.walk x d < R.walk x e := by
  induction e, hde using Nat.le_induction with
  | base => exact walk_step hk he
  | succ e hde ih => exact lt_trans (ih (by omega)) (walk_step hk he)

lemma walk_inj (hk : 2 ≤ k) (hx : d < R.len x) (hy : d < R.len y)
    (he : R.walk x d = R.walk y d) : x = y := by
  induction d with
  | zero => exact Subtype.ext he
  | succ d ih =>
    apply ih (by omega) (by omega)
    by_cases hd : d+1 < k-1
    · rw [walk,walk,if_pos hd,if_pos hd] at he
      exact R.inj d hd (walk_full x (by omega)) (walk_full y (by omega)) he
    · exact (walk_tail hk (by omega) hx).2.symm.trans
        ((congrArg R.pred he).trans (walk_tail hk (by omega) hy).2)

lemma walk_ne (hk : 2 ≤ k) (_hx : d < R.len x) (hy : e < R.len y)
    (hde : d < e) : R.walk x d ≠ R.walk y e := by
  intro he
  by_cases hd : d < k-1
  · have h1 := walk_full x hd
    rw [he] at h1
    by_cases he' : e < k-1
    · have h2 := R.unique d e (by omega) (by omega) _ h1 (walk_full y he')
      omega
    · exact disjoint_end hd h1 (walk_end hk (by omega) hy)
  have := (len_bounds y).2
  rw [show d=k-1 by omega,show e=k by omega] at he
  have hh := congrArg R.pred he
  rw [(walk_first hk x).2,(walk_last hk ((long_iff y).mpr (by omega))).2] at hh
  have hm := walk_full x (by omega : k-2 < k-1)
  rw [hh] at hm
  exact disjoint_end (by omega) hm (walk_first hk y).1

lemma onto_full (hd : d < k-1) (hz : z ∈ R.cell d) :
    ∃ x : R.Root, R.walk x d = z := by
  induction d generalizing z with
  | zero => exact ⟨⟨z,hz⟩,rfl⟩
  | succ d ih =>
    obtain ⟨y,hy,rfl⟩ := R.onto d hd z hz
    obtain ⟨x,hx⟩ := ih (by omega) hy
    exact ⟨x,by rw [walk,if_pos hd,hx]⟩

lemma onto_first (hk : 2 ≤ k) (hz : z ∈ R.ends) (hp : R.pred z ∈ R.cell (k-2)) :
    ∃ x : R.Root, R.walk x (k-1) = z := by
  obtain ⟨x,hx⟩ := onto_full (by omega) hp
  obtain ⟨h1,h2⟩ := walk_first hk x
  exact ⟨x,R.separate h1 hz (h2.trans hx)⟩

lemma onto_end (hk : 2 ≤ k) (hz : z ∈ R.ends) :
    ∃ x : R.Root, ∃ d, d < R.len x ∧ R.walk x d = z := by
  rcases pred_mem hz with hp|hp
  · obtain ⟨x,hx⟩ := onto_first hk hz hp
    exact ⟨x,k-1,by have := len_bounds x; omega,hx⟩
  · obtain ⟨x,hx⟩ := onto_first hk (mem_union_left (R.cell k) hp) (R.low _ hp)
    have hlong : R.Long x := ⟨z,hz,hx.symm⟩
    obtain ⟨h1,h2⟩ := walk_last hk hlong
    exact ⟨x,k,(long_iff x).mp hlong,R.separate h1 hz (h2.trans hx)⟩

lemma walk_onto (R : Routed n k) (hk : 2 ≤ k) (z : Cube n) :
    ∃ x : R.Root, ∃ d, d < R.len x ∧ R.walk x d = z := by
  obtain ⟨d,hd,hz⟩ := R.cover z
  by_cases h : d < k-1
  · obtain ⟨x,hx⟩ := onto_full h hz
    exact ⟨x,d,by have := len_bounds x; omega,hx⟩
  apply onto_end hk
  rcases (show d = k-1 ∨ d=k by omega) with e|e
  · exact mem_union_left _ (e ▸ hz)
  · exact mem_union_right _ (e ▸ hz)

end Furedi.Routed
