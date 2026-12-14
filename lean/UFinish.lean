import UWalk

/-! The walks are a bijective enumeration of the cube. Their cardinality
determines the number of long walks, which are then indexed first. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
variable [Target]

variable {n k : ℕ}

namespace Routed

variable (R : Routed n k)

def vertex (p : Σ x : R.Root, Fin (R.len x)) : Cube n := R.walk p.1 p.2

lemma bijective (hk : 2 ≤ k) : Function.Bijective R.vertex := by
  constructor
  · rintro ⟨x,d⟩ ⟨y,e⟩ he
    change R.walk x d.val = R.walk y e.val at he
    have h : d.val = e.val := by
      apply le_antisymm
      · exact le_of_not_gt fun h => walk_ne hk e.isLt d.isLt h he.symm
      · exact le_of_not_gt fun h => walk_ne hk d.isLt e.isLt h he
    have hxy : x = y := walk_inj hk d.isLt (by rw [h]; exact e.isLt) (he.trans
      (congrArg (R.walk y) h.symm))
    subst y
    have hd : d = e := Fin.ext h
    subst e
    rfl
  · intro z
    obtain ⟨x,d,hd,he⟩ := R.walk_onto hk z
    exact ⟨⟨x,⟨d,hd⟩⟩,he⟩

lemma roots (hk : 2 ≤ k) : Fintype.card R.Root = M n := by
  unfold Root
  rw [Fintype.card_coe,R.size 0 (by omega)]

lemma length_sum (hk : 2 ≤ k) :
    M n*k + Fintype.card {x : R.Root // R.Long x} = 2^n := by
  have hc := Fintype.card_congr (Equiv.ofBijective R.vertex (R.bijective hk))
  unfold Cube at hc
  rw [Fintype.card_sigma,Fintype.card_finset,Fintype.card_fin] at hc
  simp only [Fintype.card_fin,len,sum_add_distrib,sum_const,card_univ,smul_eq_mul,
    R.roots hk] at hc
  rw [Fintype.card_subtype,card_filter]
  exact hc

lemma long_count (hk : 2 ≤ k) (hdiv : 2^n/M n = k) :
    Fintype.card {x : R.Root // R.Long x} = 2^n % M n := by
  have h := Nat.mod_add_div (2^n) (M n)
  rw [hdiv] at h
  have h1 := R.length_sum hk
  omega

omit [Target] in
lemma initial_card {r w : ℕ} (h : r ≤ w) :
    Fintype.card {i : Fin w // i.val < r} = r := by
  let f : {i : Fin w // i.val < r} ≃ Fin r :=
    { toFun := fun i => ⟨i.val.val,i.property⟩
      invFun := fun j => ⟨j.castLE h,j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr f,Fintype.card_fin]

omit [Target] in
lemma align {α β : Type} [Fintype α] [Fintype β] (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] (h : Fintype.card α = Fintype.card β)
    (ha : Fintype.card {i // p i} = Fintype.card {x // q x}) :
    ∃ e : α ≃ β, ∀ i, p i ↔ q (e i) := by
  have hb : Fintype.card {i // ¬ p i} = Fintype.card {x // ¬ q x} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,h,ha]
  let f := Fintype.equivOfCardEq ha
  let g := Fintype.equivOfCardEq hb
  refine ⟨(Equiv.sumCompl p).symm.trans ((f.sumCongr g).trans (Equiv.sumCompl q)),?_⟩
  intro i
  obtain ⟨a,rfl⟩ := (Equiv.sumCompl p).surjective i
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.trans_apply,Equiv.sumCongr_apply]
  cases a with
  | inl a => exact iff_of_true a.property (f a).property
  | inr a => exact iff_of_false a.property (g a).property

lemma ordered (hk : 2 ≤ k) (hdiv : 2^n/M n = k) :
    ∃ e : Fin (M n) ≃ R.Root, ∀ i, uniformSizes n i = R.len (e i) := by
  have hw : 0 < M n := M_pos n
  obtain ⟨e,he⟩ := align (fun i : Fin (M n) => i.val < 2^n % M n) R.Long
    (by rw [Fintype.card_fin,R.roots hk])
    ((initial_card (Nat.mod_lt (2^n) hw).le).trans (R.long_count hk hdiv).symm)
  refine ⟨e,fun i => ?_⟩
  unfold uniformSizes len
  simp only [hdiv,he]

end Routed

theorem finish {n k : ℕ} (hk : 2 ≤ k) (lo : k*M n ≤ 2^n) (hi : 2^n < (k+1)*M n)
    (R : Routed n k) : Uniform n := by
  obtain ⟨e,he⟩ := R.ordered hk (Nat.div_eq_of_lt_le lo hi)
  let f : (Σ i, Fin (uniformSizes n i)) ≃ (Σ x : R.Root, Fin (R.len x)) :=
    Equiv.sigmaCongr e fun i => finCongr (he i)
  refine ⟨f.trans (Equiv.ofBijective R.vertex (R.bijective hk)),?_⟩
  intro i d j hdj
  change R.walk (e i) d.val < R.walk (e i) j.val
  exact Routed.walk_strict hk hdj (by rw [← he]; exact j.isLt)

end Furedi
