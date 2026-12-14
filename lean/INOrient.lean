import INDefs

/-!
# Orienting the two sets of exchangeable pairs

Each color is a matching on the labels of full chains. A subset of
edges has twice as many incidences as edges, and each endpoint can occur
at most once in each color. Hall's theorem therefore chooses distinct
heads even when the two colors have parallel edges.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Inner

variable {n q h m u r : ℕ} {A ι : Type*} {τ : A → ℕ} {rep : A → Cube n}
    {top : ↥(lev n q) ↪ A} {P : Pairs ι A} {long : Bool}
variable {B κ Z : Type*} {Q : Pairs κ B}
set_option maxHeartbeats 700000

namespace Pairs

def endpoint (P : Pairs ι A) (i : ι) (b : Bool) : A :=
  if b then P.left i else P.right i

lemma endpoint_inj (P : Pairs ι A) {i j : ι} {b c : Bool}
    (he : P.endpoint i b = P.endpoint j c) : i = j ∧ b = c := by
  cases b <;> cases c <;> simp only [endpoint,Bool.false_eq_true,if_true,if_false] at he
  · exact ⟨P.right.injective he,rfl⟩
  · exact (P.disjoint j i he.symm).elim
  · exact (P.disjoint i j he).elim
  · exact ⟨P.left.injective he,rfl⟩

def Selects (P : Pairs ι A) (H : ι → A) : Prop :=
  ∀ i, H i = P.left i ∨ H i = P.right i

def flags (P : Pairs ι A) (long : Bool) (H : ι → A) (i : ι) : Bool :=
  if H i = P.left i then !long else long

/-- A shared codomain Z identifies the two half-chains at each matching
edge. The two sets of pairs need only be disjoint within their own side. -/
theorem orient [Finite ι] [Finite κ] (P : Pairs ι A) (Q : Pairs κ B)
    (f : A ≃ Z) (g : B ≃ Z) :
    ∃ H : ι → A, ∃ K : κ → B, P.Selects H ∧ Q.Selects K ∧
      ∀ i j, f (H i) ≠ g (K j) := by
  let v : ι ⊕ κ → Bool → Z :=
    Sum.elim (fun i b => f (P.endpoint i b)) (fun j c => g (Q.endpoint j c))
  let incidence (p : (ι ⊕ κ) × Bool) : Z × Bool := (v p.1 p.2,p.1.isLeft)
  have inj : Function.Injective incidence := by
    rintro ⟨i|i,b⟩ ⟨j|j,c⟩ he
    · obtain ⟨rfl,rfl⟩ := P.endpoint_inj
        (i:=i) (j:=j) (b:=b) (c:=c) (f.injective (congrArg Prod.fst he))
      rfl
    · exact (Bool.noConfusion (show true = false from congrArg Prod.snd he))
    · exact (Bool.noConfusion (show false = true from congrArg Prod.snd he))
    · obtain ⟨rfl,rfl⟩ := Q.endpoint_inj
        (i:=i) (j:=j) (b:=b) (c:=c) (g.injective (congrArg Prod.fst he))
      rfl
  let N (e : ι ⊕ κ) := univ.image (v e)
  have hall (S : Finset (ι ⊕ κ)) : S.card ≤ (S.biUnion N).card := by
    have b : (S ×ˢ (univ : Finset Bool)).card ≤
        (S.biUnion N ×ˢ (univ : Finset Bool)).card := by
      refine card_le_card_of_injOn incidence ?_ inj.injOn
      intro p hp
      obtain ⟨he,hb⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨mem_biUnion.mpr
        ⟨p.1,he,mem_image.mpr ⟨p.2,hb,rfl⟩⟩,mem_univ _⟩
    rw [card_product,card_product,card_univ,Fintype.card_bool] at b
    exact Nat.le_of_mul_le_mul_right b (by norm_num)
  obtain ⟨t,ht,head⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  refine ⟨fun i => f.symm (t (.inl i)),fun j => g.symm (t (.inr j)),?_,?_,?_⟩
  · intro i
    obtain ⟨b,_,e⟩ := mem_image.mp (head (.inl i))
    change f (P.endpoint i b) = _ at e
    dsimp only
    rw [← e,Equiv.symm_apply_apply]
    cases b
    · exact .inr rfl
    · exact .inl rfl
  · intro j
    obtain ⟨c,_,e⟩ := mem_image.mp (head (.inr j))
    change g (Q.endpoint j c) = _ at e
    dsimp only
    rw [← e,Equiv.symm_apply_apply]
    cases c
    · exact .inr rfl
    · exact .inl rfl
  · intro i j
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    intro eq
    cases ht eq

end Pairs

lemma Pieces.shape {H : ι → A} (hH : P.Selects H)
    (C : Pieces q τ rep P long (P.flags long H)) (a : A) :
    (C.block a).card = τ a + (if long then 1 else 0) ∨
      ((C.block a).card = τ a + (if long then 0 else 1) ∧ ∃ i, H i = a) := by
  by_cases hp : P.Paired a
  · obtain ⟨i,e|e⟩ := hp
    · subst a
      rw [C.left_size,Pairs.flags]
      by_cases hi : H i = P.left i
      · right
        exact ⟨by cases long <;> simp [hi],i,hi⟩
      exact .inl (by rw [if_neg hi])
    subst a
    rw [C.right_size,Pairs.flags]
    by_cases hi : H i = P.left i
    · left
      cases long <;> simp [hi]
    right
    exact ⟨by rw [if_neg hi],i,(hH i).resolve_left hi⟩
  exact .inl (C.fixed_size a hp)

end Furedi.Inner
