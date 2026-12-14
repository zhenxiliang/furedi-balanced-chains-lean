/- Independent assembly, transport to arbitrary finite ground sets, and literal rank labels.
   Required Notice: Copyright (c) 2026 甄喜亮、胡涵
   https://polyformproject.org/licenses/noncommercial/1.0.0 -/
import Furedi
import Statements

namespace Independent
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 320

/- Assemble all three numerical regimes directly at the *actual* quotient. -/
theorem high (n m : ℕ) (odd : n=2*m+1) (lo : 4203≤n)
    (π : ↥(Furedi.lev n m) ≃ ↥(Furedi.lev n (m+1))) (inc : ∀ u,u.val⊆(π u).val) :
    Nonempty (Furedi.Inner.CentralPartition π) := by
  have v := Furedi.Outer.Design.dimensions odd lo
  have b := Furedi.Outer.Design.all_bases odd lo
  by_cases a : 10000≤Furedi.Outer.Design.quotient n
  · exact Furedi.Outer.Design.Chart.high_central b a π inc
  by_cases c : 400≤Furedi.Outer.Design.quotient n
  · exact Furedi.Outer.Design.Panels.Map.all_panels v b c (by omega) π inc
  refine Furedi.Outer.Design.Middle.all_of_whole v b (by omega) ?_ π inc
  intro mode
  exact (Furedi.Outer.Design.Middle.complete _ v.height (by omega) mode).sound

theorem matched (m : ℕ) (lo : 26≤m)
    (π : ↥(Furedi.lev (2*m+1) m) ≃ ↥(Furedi.lev (2*m+1) (m+1)))
    (inc : ∀ u,u.val⊆(π u).val) : Nonempty (Furedi.Inner.CentralPartition π) := by
  by_cases stop : 2101≤m
  · exact high _ _ rfl (by omega) π inc
  have v : Furedi.Outer.FiniteTable.Solved (2*m+1) := by
    by_cases b : m≤59
    · exact (Furedi.Outer.smallByHalf lo b).solved (Furedi.Outer.boundByHalf lo b)
    exact Furedi.Outer.FiniteTable.all_by_half (by omega) (by omega)
  have h := v.2
  rw [show (2*m+1)/2=m by omega] at h
  exact h π inc

theorem odd (m : ℕ) : Furedi.BalancedMin (2*m+1) := by
  rcases le_or_gt m 25 with small|big
  · exact Furedi.balancedMin_odd_le_51 small
  obtain ⟨π,inc⟩ := Furedi.Inner.central_matching (rfl : 2*m+1=2*m+1)
  obtain ⟨D⟩ := matched m big π inc
  exact D.balanced rfl

theorem independent : Question.ordered := by
  intro n
  change Furedi.BalancedMin n
  cases n with
  | zero => exact Furedi.balancedMin_0
  | succ k =>
    rcases show k+1=2*(k/2)+1 ∨ k+1=2*(k/2)+2 by omega with h|h
    · rw [h]
      exact odd _
    rw [h]
    exact (odd (k/2)).even

/-- The same object discharges the exact raw question under arbitrary renaming of
    the ground set. Do not use the project's conversion to an unordered family. -/
theorem onAllGrounds (α : Type*) [Fintype α] : Question.onSets α := by
  let n := Fintype.card α
  let σ : α ≃ Fin n := Fintype.equivFin α
  let toS : Finset (Fin n) ↪ Set α :=
    ⟨fun X => {u | σ u ∈ X}, by
      intro X Y he
      ext i
      obtain ⟨a,rfl⟩ := σ.surjective i
      exact Set.ext_iff.mp he a⟩
  have onto : Function.Surjective toS := by
    intro X
    refine ⟨univ.filter (fun i => σ.symm i ∈ X),?_⟩
    ext a
    change σ a ∈ univ.filter (fun i => σ.symm i ∈ X) ↔ _
    simp
  have order (X Y : Finset (Fin n)) (lt : X ⊂ Y) : toS X ⊂ toS Y := by
    refine ⟨fun _ h => lt.1 h,fun back => lt.2 ?_⟩
    intro i hi
    obtain ⟨a,rfl⟩ := σ.surjective i
    exact back (show a ∈ toS Y from hi)
  obtain ⟨f,hf⟩ := (show Question.enumerated n from independent n)
  let row (i : Fin (Question.w n)) (j : Fin (Question.size n i)) := toS (f ⟨i,j⟩)
  let block (i : Fin (Question.w n)) : Finset (Set α) := univ.image (row i)
  have unique : ∀ X, ∃! i, X ∈ block i := by
    intro X
    obtain ⟨Y,rfl⟩ := onto X
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective Y
    refine ⟨i,mem_image.mpr ⟨j,mem_univ _,rfl⟩,?_⟩
    intro k hk
    obtain ⟨v,_,h⟩ := mem_image.mp hk
    exact (Sigma.mk.inj (f.injective (toS.injective h))).1
  have size (i) : (block i).card=Question.size n i := by
    have h : Function.Injective (row i) := by
      intro x y he
      exact (Sigma.mk.inj (f.injective (toS.injective he))).2 |> eq_of_heq
    rw [show block i = univ.image (row i) from rfl,card_image_of_injective _ h,
        card_univ,Fintype.card_fin]
  have nz (i) : (block i).Nonempty := by
    rw [← card_pos,size,Question.size]
    have pos : 0<Question.w n := Nat.choose_pos (Nat.div_le_self _ _)
    have up : Question.w n ≤ 2^n := by
      unfold Question.w
      exact Furedi.W_bounded _
    exact lt_of_lt_of_le ((Nat.one_le_div_iff pos).mpr up) (Nat.le_add_right _ _)
  have inject : Function.Injective block := by
    intro i j e
    obtain ⟨X,h⟩ := nz i
    exact (unique X).unique h (e ▸ h)
  refine ⟨univ.image block,?_,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ inject,card_univ,Fintype.card_fin]
    rfl
  · intro B hB
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact nz _
  · intro B hB X hX Y hY hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hB
    obtain ⟨u,_,rfl⟩ := mem_image.mp hX
    obtain ⟨v,_,rfl⟩ := mem_image.mp hY
    rcases lt_trichotomy u v with h|h|h
    · exact .inl (order _ _ (hf i h))
    · exact (hne (congrArg (row i) h)).elim
    exact .inr (order _ _ (hf i h))
  · intro X
    obtain ⟨i,hX,h⟩ := unique X
    refine ⟨block i,⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,hX⟩,?_⟩
    rintro B ⟨hB,u⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp hB
    exact congrArg block (h _ u)
  · intro B hB D hD
    obtain ⟨i,_,rfl⟩ := mem_image.mp hB
    obtain ⟨j,_,rfl⟩ := mem_image.mp hD
    rw [size,size,Question.size,Question.size,abs_le]
    split_ifs <;> omega

def rename (n m : ℕ) : Question.rank n m ≃ ↥(Furedi.lev n m) where
  toFun x := ⟨x.val,Furedi.in_lev.mpr x.property⟩
  invFun x := ⟨x.val,Furedi.in_lev.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rawLabels : Question.rawMatching := by
  intro m lo
  let n := 2*m+1
  let a := rename n m
  let b := rename n (m+1)
  constructor
  · obtain ⟨π,inc⟩ := Furedi.Inner.central_matching (rfl : n=2*m+1)
    exact ⟨(a.trans π).trans b.symm,fun x => inc (a x)⟩
  intro f sub
  let π := (a.symm.trans f).trans b
  obtain ⟨D⟩ := matched m lo π (fun u => sub (a.symm u))
  refine ⟨fun x => D.block (a x),?_,fun x => D.central (a x),
    fun i X hx Y hy => D.part.chain _ _ _ hx hy,?_,fun i j => D.balance (a i) (a j)⟩
  · rw [Fintype.card_congr a,Fintype.card_coe,Furedi.lev_card]
  intro X
  obtain ⟨i,e⟩ := D.part.cover X trivial
  refine ⟨a.symm i,?_,fun j h => ?_⟩
  · exact e
  exact a.injective (D.part.unique _ _ X h e)

/-- Check an explicit label permutation with both allowable lengths. -/
theorem noncanonical :
    ∃ C : Fin 3 → Finset (Finset (Fin 3)),
      (C 0).card = 2 ∧ (C 1).card = 3 ∧ (C 2).card = 3 ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧ (∀ X, ∃! i, X ∈ C i) := by
  let t : Fin (Nat.choose 3 (3/2)) → ℕ := fun i => if i.val=0 then 2 else 3
  have total : ∑ i,t i = 2^3 := by decide +kernel
  have eq : ∀ i j,t i ≤ t j+1 := by intro i j; dsimp [t]; split_ifs <;> omega
  obtain ⟨C,a,b,c⟩ := Furedi.labeled 3 t total eq
  exact ⟨C,(a (0 : Fin 3)).2,(a (1 : Fin 3)).2,(a (2 : Fin 3)).2,b,c⟩

/-- A vacuous label assumption for positive width would be caught at dimension zero. -/
theorem zero :
    ∃ C : Fin 1 → Finset (Finset (Fin 0)), (C 0).card = 1 ∧ (∅ : Finset (Fin 0)) ∈ C 0 := by
  obtain ⟨C,_,_,cover,size,_⟩ := Furedi.furedi 0
  obtain ⟨i,hi,_⟩ := cover ∅
  have e : i = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) i 0
  refine ⟨C,size (0 : Fin 1),?_⟩
  rw [e] at hi
  exact hi


/-- Positivity, total volume, width and the individual rank limit do not suffice for
    an arbitrary unbalanced length list. Two five-point chains would both need ∅. -/
def excessive (i : Fin 6) := if i.val<2 then 5 else if i.val<4 then 2 else 1

theorem twoFull :
    Nat.choose 4 (4/2) = 6 ∧ (∑ i,excessive i) = 2^4 ∧
    (∀ i, 0<excessive i ∧ excessive i≤5) ∧
    ¬ ∃ C : Fin 6 → Finset (Finset (Fin 4)),
      (∀ i,(C i).card = excessive i) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃! i, X ∈ C i) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨C,size,chain,cover⟩
  have full (i : Fin 6) (h : excessive i=5) : (∅ : Finset (Fin 4)) ∈ C i := by
    have inj : Set.InjOn (@Finset.card (Fin 4)) (↑(C i) : Set (Finset (Fin 4))) := by
      intro x hx y hy e
      rcases chain _ _ hx _ hy with a|a
      · exact eq_of_subset_of_card_le a e.ge
      exact (eq_of_subset_of_card_le a e.le).symm
    have subset : (C i).image Finset.card ⊆ range 5 := by
      intro r hr
      obtain ⟨x,_,rfl⟩ := mem_image.mp hr
      have b := card_le_univ x
      rw [Fintype.card_fin] at b
      exact mem_range.mpr (by omega)
    have eq := eq_of_subset_of_card_le subset (by rw [card_range,card_image_iff.mpr inj,size,h])
    have zero_in : 0 ∈ (C i).image Finset.card := eq.symm ▸ mem_range.mpr (by decide : 0<5)
    obtain ⟨x,hx,hc⟩ := mem_image.mp zero_in
    exact (card_eq_zero.mp hc) ▸ hx
  have eq : (0:Fin 6)=1 := (cover ∅).unique (full 0 rfl) (full 1 rfl)
  exact (by decide : (0:Fin 6)≠1) eq

/-- Saturation expressed as no omitted intermediate cardinality is already impossible
    at dimension seven for a balanced minimum partition. -/
theorem jumpNeeded :
    Nat.choose 7 3=35 ∧ 2^7/35=3 ∧ 0<2^7%35 ∧
    ¬ ∃ C : Fin 35 → Finset (Finset (Fin 7)),
      (∀ i, (C i).card ≤ 4) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ X, ∃ i, X ∈ C i) ∧
      (∀ i, ∀ X ∈ C i, ∀ Y ∈ C i, ∀ r, X.card ≤ r → r ≤ Y.card →
        ∃ Z ∈ C i, Z.card = r) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨C,bound,chain,cover,interval⟩
  choose block in_block using cover
  let f : ↥(Furedi.lev 7 4) → Fin 35 := fun x => block x.val
  have perm : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · intro x y e
      have hz : y.val ∈ C (f x) := e.symm ▸ (show y.val ∈ C (f y) from in_block _)
      have ranks := (Furedi.in_lev.mp x.property).trans (Furedi.in_lev.mp y.property).symm
      apply Subtype.ext
      rcases chain (f x) _ (in_block _) _ hz with s|s
      · exact eq_of_subset_of_card_le s ranks.ge
      exact (eq_of_subset_of_card_le s ranks.le).symm
    rw [Fintype.card_coe,Furedi.lev_card,Fintype.card_fin]
    decide +kernel
  obtain ⟨x,hx⟩ := perm.surjective (block ∅)
  have hx' : x.val ∈ C (block ∅) := hx ▸ (show x.val ∈ C (f x) from in_block _)
  have sub : range 5 ⊆ (C (block ∅)).image Finset.card := by
    intro r hr
    obtain ⟨z,hz,h⟩ := interval _ ∅ (in_block _) x.val hx' r (Nat.zero_le _)
      (by rw [Furedi.in_lev.mp x.property]; exact Nat.le_of_lt_succ (mem_range.mp hr))
    exact mem_image.mpr ⟨z,hz,h⟩
  have bad := (card_le_card sub).trans (card_image_le.trans (bound _))
  rw [card_range] at bad
  omega

/-- A bijection alone need not extend. The complement bijection in odd dimension
    sends a nonempty lower middle point to an incomparable point. -/
theorem complementImpossible (m : ℕ) (pos : 0<m) (X : Finset (Fin (2*m+1)))
    (size : X.card=m) : Xᶜ.card=m+1 ∧ ¬ (X ⊆ Xᶜ ∨ Xᶜ ⊆ X) := by
  have large : Xᶜ.card=m+1 := by rw [Finset.card_compl,Fintype.card_fin,size]; omega
  refine ⟨large,?_⟩
  rintro (h|h)
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card from size.symm ▸ pos)
    exact (mem_compl.mp (h ha)) ha
  have b := card_le_card h
  omega

end
end Independent
