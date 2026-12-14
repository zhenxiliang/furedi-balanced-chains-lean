import FTDefs

/-! Turn numerical tile positions into disjoint labeled requests. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace Slots
variable (S : Slots b q J)

lemma token_uses (j : J) (a : S.Label) :
    (S.token j).Uses S.pairs a ↔ S.slot a = j := by
  unfold token
  split
  · cases a <;> simp [Rewire.Token.Uses,pairs,slot,Subtype.ext_iff]
  split
  · cases a <;> simp [Rewire.Token.Uses,slot,Subtype.ext_iff]
  rename_i _ h
  cases a with
  | inl x => simp [Rewire.Token.Uses,slot]
  | inr x =>
    have e : x.val ≠ j := fun hx => h (hx ▸ x.property)
    simp [Rewire.Token.Uses,slot,e]

lemma token_unique (a : S.Label) : ∃! j, (S.token j).Uses S.pairs a :=
  ⟨S.slot a,(S.token_uses _ _).mpr rfl,fun j hj => ((S.token_uses j a).mp hj).symm⟩

lemma token_valid (j : J) : (S.token j).Valid S.pairs := by
  unfold token
  split
  · exact trivial
  rename_i h
  have unpaired (a : S.Label) (ha : S.slot a = j) : ¬S.pairs.Paired a := by
    rintro ⟨i,e|e⟩
    · have t : i.val = j := (congrArg S.slot e).trans ha
      exact h (t ▸ i.property)
    have t : i.val = j := (congrArg S.slot e).trans ha
    exact h (t ▸ i.property)
  split
  · exact ⟨unpaired _ rfl,unpaired _ rfl,by simp⟩
  exact unpaired _ rfl

lemma token_len (long : Bool) (j : J) :
    (S.token j).len S.kind S.pairs long = (S.tile j).len long := by
  unfold token
  split
  · rename_i h
    change (S.tile j).left + (S.tile j).right + 1 = _
    cases e : S.tile j <;> simp [e,Tile.switch,Tile.left,Tile.right,Tile.len] at h ⊢
  rename_i h
  split
  · rename_i g
    change (S.tile j).left + (S.tile j).right + 2*(if long then 1 else 0) = _
    cases e : S.tile j <;>
      simp [e,Tile.switch,Tile.paired,Tile.left,Tile.right,Tile.len] at h g ⊢
  rename_i g
  change (S.tile j).left + (if long then 1 else 0) = _
  cases e : S.tile j <;> simp [e,Tile.paired,Tile.left,Tile.len] at g ⊢

lemma kind_lt (hf : ∀ j, (S.tile j).fits h) (a : S.Label) : S.kind a < h := by
  cases a with
  | inl j => exact (Tile.fits_iff.mp (hf j)).1
  | inr j => exact (Tile.fits_iff.mp (hf j.val)).2

lemma color_inj {a a' : S.Label} (hs : S.slot a = S.slot a')
    (he : a.isLeft = a'.isLeft) : a = a' := by
  cases a <;> cases a' <;> simp [slot,Subtype.ext_iff] at hs he ⊢ <;> assumption

variable [Fintype J]

lemma hits (t : ℕ) :
    (univ.filter fun a => S.kind a = t).card = ∑ j, (S.tile j).hits t := by
  have e : (∑ d : S.Double, if (S.tile d.val).right = t then 1 else 0) =
      ∑ j, if (S.tile j).paired && (S.tile j).right == t then 1 else 0 := by
    rw [← sum_subtype (univ.filter fun j => (S.tile j).paired)
      (fun j => by simp) (fun j => if (S.tile j).right = t then 1 else 0),sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : (S.tile j).paired <;> simp [h]
  rw [card_filter,Fintype.sum_sum_type]
  simp only [kind,Sum.elim_inl,Sum.elim_inr,Tile.hits,sum_add_distrib,e]

variable [Fintype R]

private lemma reserve_iff {A : Type} [Fintype A] {τ : A → ℕ} {top : R ↪ A} {a : A} :
    a ∈ reserve τ top q u ↔ τ a+q = u ∧ ∀ i, top i ≠ a := by
  simp [reserve]

lemma fresh_of_reserve {a : S.Label} (ha : a ∈ reserve S.kind S.primary q u) :
    S.Fresh (u-q) (S.slot a) := by
  obtain ⟨he,hn⟩ := reserve_iff.mp ha
  have ht : S.kind a = u-q := by omega
  cases a with
  | inl j =>
    left
    refine ⟨ht,?_⟩
    rintro ⟨i,rfl⟩
    exact hn i rfl
  | inr j => exact .inr ⟨j.property,ht⟩

lemma twice (hu : S.Unique) (u : ℕ) (x : Site b q) :
    weight S.kind S.primary S.rep u x ≤ 2 := by
  unfold weight
  apply le_trans _ (show (univ : Finset Bool).card ≤ 2 by simp)
  refine card_le_card_of_injOn Sum.isLeft (fun _ _ => mem_univ _) ?_
  intro a ha c hc e
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hc,ec⟩ := mem_filter.mp hc
  exact S.color_inj (hu _ _ _ (S.fresh_of_reserve ha) (S.fresh_of_reserve hc)
    (ea.trans ec.symm)) e

lemma special_zero (x : Site b q)
    (h : ∀ j, S.Fresh 0 j → S.mark j = x → False) :
    weight S.kind S.primary S.rep q x = 0 := by
  rw [weight,card_eq_zero]
  apply eq_empty_of_forall_not_mem
  intro a ha
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  have f := S.fresh_of_reserve ha
  rw [Nat.sub_self] at f
  exact h _ f ea

lemma special_one (hu : S.Unique) (x : Site b q)
    (h : ∀ j, S.Fresh 0 j → S.mark j = x → j ∈ Set.range S.start) :
    weight S.kind S.primary S.rep q x ≤ 1 := by
  apply le_trans _ (show ({false} : Finset Bool).card ≤ 1 by simp)
  have mem (a : S.Label) (ha : a ∈ (reserve S.kind S.primary q q).filter
      (fun a => S.rep a = x)) : a.isLeft ∈ ({false} : Finset Bool) := by
    cases a with
    | inr i => simp
    | inl j =>
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      have f := S.fresh_of_reserve ha
      rw [Nat.sub_self] at f
      obtain ⟨i,e⟩ := h j f ea
      exact ((reserve_iff.mp ha).2 i (congrArg Sum.inl e)).elim
  refine card_le_card_of_injOn Sum.isLeft mem ?_
  intro a ha c hc e
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hc,ec⟩ := mem_filter.mp hc
  exact S.color_inj (hu _ _ _ (S.fresh_of_reserve ha) (S.fresh_of_reserve hc)
    (ea.trans ec.symm)) e

theorem tickets (d : Params n m q h) (v : Inventory n q b)
    (hf : ∀ j, (S.tile j).fits h)
    (hz : ∀ i, (S.tile (S.start i)).left = 0)
    (ht : ∀ i, S.mark (S.start i) = Site.top v.born i)
    (hc : ∀ t<h, ∑ j, (S.tile j).hits t = demand n q t)
    (hu : S.Unique) (hs : S.Special) :
    Tickets n m h b S.kind S.primary S.rep := by
  refine ⟨d.dim,d.odd,d.cut,d.depth,d.low,d.near,v,S.kind_lt hf,
    hz,ht,fun t he => (S.hits t).trans (hc t he),fun u _ => S.twice hu u,?_⟩
  rcases hs with a|a
  · left
    intro x hx
    apply S.special_zero x
    intro j hj e
    have := a j hj
    rw [e] at this
    omega
  right
  constructor
  · intro x hx
    apply S.special_one hu
    intro j hj e
    have b := a j hj
    rw [e] at b
    rcases b with b|b
    · exact b.2
    omega
  intro x hx hy
  apply S.special_zero x
  intro j hj e
  have b := a j hj
  rw [e] at b
  omega

end Slots
end

end Furedi.Outer.FiniteTable
