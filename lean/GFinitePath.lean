import GFiniteCert

/-!
# From a permutation with marked breaks to a chain partition

Insert one extra point per desired chain. A permutation on this enlarged
set encodes the chains as excursions between the extra points. Local
inequalities propagate an interval enclosing each prefix length.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi

variable {n m k : ℕ}

/-- Reindex any equitable partition by putting the longer rows first. -/
theorem Partitions.reorder {s : Fin m → ℕ} (h : Partitions n m s) (hm : 0 < m)
    (hk : k = 2^n / m) (bounds : ∀ i, k ≤ s i ∧ s i ≤ k+1) :
    Partitions n m (quota (2^n) m) := by
  obtain ⟨f,hf⟩ := h
  let p (i : Fin m) := i.val < 2^n % m
  let q (i : Fin m) := k < s i
  have sizes (i : Fin m) : s i = k + if q i then 1 else 0 := by
    have := bounds i
    unfold q
    split <;> omega
  have hc : Fintype.card {i // p i} = Fintype.card {i // q i} := by
    have ht := Fintype.card_congr f
    unfold Cube at ht
    rw [Fintype.card_sigma,Fintype.card_finset,Fintype.card_fin] at ht
    simp only [Fintype.card_fin,sizes,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at ht
    rw [show Fintype.card {i // p i} = 2^n % m from quota_card_initial (Nat.mod_lt _ hm).le,
      Fintype.card_subtype,card_filter]
    have := Nat.mod_add_div (2^n) m
    rw [← hk] at this
    omega
  have hd : Fintype.card {i // ¬ p i} = Fintype.card {i // ¬ q i} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hc]
  let a := Fintype.equivOfCardEq hc
  let b := Fintype.equivOfCardEq hd
  let e := (Equiv.sumCompl p).symm.trans ((a.sumCongr b).trans (Equiv.sumCompl q))
  have he (i : Fin m) : quota (2^n) m i = s (e i) := by
    have h : p i ↔ q (e i) := by
      obtain ⟨x,rfl⟩ := (Equiv.sumCompl p).surjective i
      simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply]
      cases x with
      | inl x => exact iff_of_true x.property (a x).property
      | inr x => exact iff_of_false x.property (b x).property
    rw [sizes]
    change (2^n / m + if p i then 1 else 0) = _
    simp only [← hk,h]
  let g : (Σ i, Fin (quota (2^n) m i)) ≃ (Σ i, Fin (s i)) :=
    Equiv.sigmaCongr e fun i => finCongr (he i)
  refine ⟨g.trans f,?_⟩
  intro i x y hxy
  exact hf (e i) (a := Fin.cast (he i) x) (b := Fin.cast (he i) y) hxy

namespace Breaks

abbrev Aug (n m : ℕ) := Cube n ⊕ Fin m

def Step (k : ℕ) (lo hi : Cube n → ℕ) : Aug n m → Aug n m → Prop
  | .inr _, .inr _ => False
  | .inr _, .inl y => lo y ≤ 1 ∧ 1 ≤ hi y
  | .inl x, .inl y => x < y ∧ lo y ≤ lo x + 1 ∧ hi x + 1 ≤ hi y
  | .inl x, .inr _ => k ≤ lo x ∧ hi x ≤ k+1

structure Tour (n m k : ℕ) where
  lo : Cube n → ℕ
  hi : Cube n → ℕ
  next : Equiv.Perm (Aug n m)
  step : ∀ z, Step k lo hi z (next z)

namespace Tour

variable (p : Tour n m k)

def atTime (i : Fin m) (d : ℕ) := p.next^[d] (.inr i)

@[simp] lemma at_zero (i : Fin m) : p.atTime i 0 = .inr i := rfl

lemma at_succ (i : Fin m) (d : ℕ) :
    p.atTime i (d+1) = p.next (p.atTime i d) :=
  Function.iterate_succ_apply' _ _ _

lemma returns (i : Fin m) : ∃ d, ∃ j, p.atTime i (d+1) = .inr j := by
  obtain ⟨d,hd,he⟩ := p.next.injective.mem_periodicPts (.inr i)
  cases d with
  | zero => exact (lt_irrefl _ hd).elim
  | succ d => exact ⟨d,i,he⟩

def len (i : Fin m) := Nat.find (p.returns i)

lemma stop (i : Fin m) : ∃ j, p.atTime i (p.len i+1) = .inr j :=
  Nat.find_spec (p.returns i)

def point (i : Fin m) (d : ℕ) : Cube n :=
  Sum.elim id (fun _ => ∅) (p.atTime i (d+1))

variable {p} {i j : Fin m} {d e : ℕ}

lemma interior (h : d < p.len i) : p.atTime i (d+1) = .inl (p.point i d) := by
  unfold point
  cases he : p.atTime i (d+1) with
  | inl x => rfl
  | inr j => exact (Nat.find_min (p.returns i) h ⟨j,he⟩).elim

lemma along (p : Tour n m k) (i : Fin m) (d : ℕ) :
    Step k p.lo p.hi (p.atTime i d) (p.atTime i (d+1)) := by
  rw [at_succ]
  exact p.step _

lemma inside (h : d+1 < p.len i) :
    p.point i d < p.point i (d+1) ∧
    p.lo (p.point i (d+1)) ≤ p.lo (p.point i d) + 1 ∧
    p.hi (p.point i d) + 1 ≤ p.hi (p.point i (d+1)) := by
  have u := p.along i (d+1)
  rw [interior (show d < p.len i by omega), interior h] at u
  exact u

lemma prefix_bound (h : d < p.len i) :
    p.lo (p.point i d) ≤ d+1 ∧ d+1 ≤ p.hi (p.point i d) := by
  induction d with
  | zero =>
    have u := p.along i 0
    rw [at_zero,interior h] at u
    exact u
  | succ d ih =>
    have := ih (by omega)
    have := (inside h).2
    omega

lemma bounds (p : Tour n m k) (i : Fin m) : k ≤ p.len i ∧ p.len i ≤ k+1 := by
  obtain ⟨j,hj⟩ := p.stop i
  have hh := p.along i (p.len i)
  rw [hj] at hh
  cases h : p.len i with
  | zero =>
    rw [h,at_zero] at hh
    exact False.elim hh
  | succ d =>
    have hd : d < p.len i := by omega
    rw [h,interior hd] at hh
    change k ≤ p.lo (p.point i d) ∧ p.hi (p.point i d) ≤ k+1 at hh
    have := prefix_bound hd
    omega

lemma strict (hd : d < e) (he : e < p.len i) : p.point i d < p.point i e := by
  induction e,hd using Nat.le_induction with
  | base => exact (inside he).1
  | succ e _ ih => exact (ih (by omega)).trans (inside he).1

lemma unique (hd : d ≤ p.len i) (he : e ≤ p.len j)
    (eq : p.atTime i d = p.atTime j e) : i = j ∧ d = e := by
  induction d generalizing e with
  | zero =>
    cases e with
    | zero => exact ⟨Sum.inr.inj eq,rfl⟩
    | succ e => rw [at_zero,interior (show e < p.len j by omega)] at eq; contradiction
  | succ d ih =>
    cases e with
    | zero => rw [interior (show d < p.len i by omega),at_zero] at eq; contradiction
    | succ e =>
      rw [at_succ,at_succ] at eq
      obtain ⟨h1,h2⟩ := ih (by omega) (by omega : e ≤ p.len j) (p.next.injective eq)
      exact ⟨h1,congrArg Nat.succ h2⟩

lemma covers (p : Tour n m k) (z : Cube n) : ∃ i d, d < p.len i ∧ p.point i d = z := by
  induction z using WellFounded.induction (measure (Finset.card (α:=Fin n))).wf with
  | h z ih =>
    obtain ⟨x,hx⟩ := p.next.surjective (.inl z)
    have step := p.step x
    rw [hx] at step
    obtain ⟨i,d,hd,he⟩ : ∃ i d, d ≤ p.len i ∧ p.atTime i d = x := by
      cases x with
      | inr i => exact ⟨i,0,Nat.zero_le _,rfl⟩
      | inl y =>
        have h : y < z := step.1
        obtain ⟨i,d,hd,rfl⟩ := ih y (Finset.card_lt_card h)
        exact ⟨i,d+1,hd,interior hd⟩
    have hh : p.atTime i (d+1) = .inl z := by rw [at_succ,he,hx]
    have hlt : d < p.len i := by
      refine lt_of_le_of_ne hd ?_
      rintro rfl
      obtain ⟨j,hj⟩ := p.stop i
      rw [hj] at hh
      contradiction
    exact ⟨i,d,hlt,Sum.inl.inj ((interior hlt).symm.trans hh)⟩

theorem partition (p : Tour n m k) : Partitions n m p.len := by
  let f (x : Σ i, Fin (p.len i)) := p.point x.1 x.2.val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,d⟩ ⟨j,e⟩ (h : p.point i d.val = p.point j e.val)
      have eq : p.atTime i (d.val+1) = p.atTime j (e.val+1) := by
        rw [interior d.isLt,interior e.isLt,h]
      obtain ⟨rfl,hde⟩ := unique d.isLt e.isLt eq
      have h' : d = e := Fin.ext (Nat.succ.inj hde)
      subst e
      rfl
    · intro z
      obtain ⟨i,d,hd,h⟩ := p.covers z
      exact ⟨⟨i,⟨d,hd⟩⟩,h⟩
  exact ⟨Equiv.ofBijective f hf,fun _ _ e h => strict h e.isLt⟩

end Tour
end Breaks
end Furedi
