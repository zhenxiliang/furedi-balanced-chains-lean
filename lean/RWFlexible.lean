import INAbstract
import RWSimple
import RWSplice
import RWToken

/-!
# Deterministic outer-band reduction

The two matching hypotheses mention only the original endpoint marks.
The order of quantifiers lets the two copies of the outer band use the
same routed words and choose the shared vertices independently.
-/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {R J A ι : Type} {b : R → ℕ} {q : ℕ} {C : Cuts b q J}
    {tag : J → Token ι A} {τ : A → ℕ} {rep : A → Site b q} {P : Inner.Pairs ι A}
    {long : Bool} {le : Site b q → Site b q → Prop}
    {G₁ G₂ : Type} {K₁ : G₁ → Type} {K₂ : G₂ → Type}

namespace Cuts.Valid

variable (V : C.Valid tag τ rep P long)

def slot (a : A) : J := (V.labels a).exists.choose

lemma uses (a : A) : (tag (V.slot a)).Uses P a :=
  (V.labels a).exists.choose_spec

lemma slot_eq {j : J} {a : A} (h : (tag j).Uses P a) : V.slot a = j :=
  (V.labels a).unique (V.uses a) h

end Cuts.Valid

namespace Route

variable [Fintype J] [Fintype R] (D : Route C le)
    (packed : C.Packed) (V : C.Valid tag τ rep P long)
    {x y : Site b q} {j k : J}

include packed in
lemma nodup (j : J) : (D.word j).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro x
  rw [← D.occurs_once packed x]
  exact single_le_sum (f := fun j => (D.word j).count x) (fun _ _ => Nat.zero_le _) (mem_univ j)

include packed in
lemma cover (x : Site b q) : ∃ j, x ∈ D.word j := by
  by_contra h
  push_neg at h
  have hz : (∑ j, (D.word j).count x) = 0 :=
    sum_eq_zero (fun j _ => List.count_eq_zero.mpr (h j))
  rw [D.occurs_once packed x] at hz
  exact Nat.one_ne_zero hz

include packed in
lemma unique (hx : x ∈ D.word j) (hy : x ∈ D.word k) : j = k := by
  by_contra h
  let f := fun i => (D.word i).count x
  have hs : ∑ i, f i = 1 := D.occurs_once packed x
  have hj : 0 < f j := List.count_pos_iff.mpr hx
  have hk : 0 < f k := List.count_pos_iff.mpr hy
  have hb : f k ≤ ∑ i ∈ univ.erase j, f i :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,mem_univ k⟩)
  rw [← add_sum_erase univ f (mem_univ j)] at hs
  omega

variable (θ : ι → Bool)

def block (a : A) : Finset (Site b q) :=
  ((tag (V.slot a)).alloc τ P long θ (D.word (V.slot a)) a).toFinset

omit [Fintype J] [Fintype R] in
lemma mem_block {a : A} :
    x ∈ D.block V θ a ↔ x ∈ (tag (V.slot a)).alloc τ P long θ (D.word (V.slot a)) a :=
  List.mem_toFinset

omit [Fintype J] [Fintype R] in
lemma mem_word {a : A} (hx : x ∈ D.block V θ a) : x ∈ D.word (V.slot a) :=
  Token.subset ((D.mem_block V θ).mp hx)

include packed in
lemma card_block (a : A) : (D.block V θ a).card =
    ((tag (V.slot a)).alloc τ P long θ (D.word (V.slot a)) a).length :=
  List.toFinset_card_of_nodup (Token.nodup (D.nodup packed _))

omit [Fintype J] [Fintype R] in
include V in
lemma token_len (j : J) : (D.word j).length = (tag j).len τ P long :=
  (D.length_word j).trans (V.lengths j)

def pieces
    (ht : ∀ {x y z}, le x y → le y z → le x z)
    (hr : ∀ x y, Site.follows x y → le x y)
    (packed : C.Packed) : AbstractPieces le τ rep P long θ where
  block := D.block V θ
  cover x := by
    obtain ⟨j,hx⟩ := D.cover packed x
    obtain ⟨a,ha,h⟩ := Token.cover (V.valid j) τ long θ hx
    refine ⟨a,(D.mem_block V θ).mpr ?_⟩
    rw [V.slot_eq ha]
    exact h
  unique a c x hx hy := by
    have e := D.unique packed (D.mem_word V θ hx) (D.mem_word V θ hy)
    have h := V.uses a
    have h' := (D.mem_block V θ).mp hx
    rw [e] at h h'
    exact Token.unique (V.valid _) (D.nodup packed _) h (V.uses c)
      h' ((D.mem_block V θ).mp hy)
  chain _ _ _ hx hy := D.chain ht hr (D.mem_word V θ hx) (D.mem_word V θ hy)
  below a x hx := by
    have h := D.mem_word V θ hx
    rw [V.marks _ a (V.uses a) (D.pos h)]
    exact D.below ht hr h _
  left_size i := (D.card_block packed V θ _).trans
    (Token.left_size (V.valid _) i (V.uses _) (D.token_len V _) θ)
  right_size i := (D.card_block packed V θ _).trans
    (Token.right_size (V.valid _) i (V.uses _) (D.token_len V _) θ)
  fixed_size a ha := (D.card_block packed V θ _).trans
    (Token.fixed_size (V.valid _) (V.uses _) ha (D.token_len V _) θ)

end Route

variable [Fintype J] [Fintype R]

theorem Wiring.flexible (W : Wiring C G₁ K₁ G₂ K₂)
    (V : C.Valid tag τ rep P long) (le : Site b q → Site b q → Prop)
    (htrans : ∀ {x y z}, le x y → le y z → le x z)
    (hrod : ∀ x y, Site.follows x y → le x y)
    (match₁ : ∀ g, ∃ σ : Equiv.Perm (K₁ g), ∀ i, le (W.low₁ g i) (W.high₁ g (σ i)))
    (match₂ : ∀ g, ∃ σ : Equiv.Perm (K₂ g), ∀ i, le (W.low₂ g i) (W.high₂ g (σ i))) :
    AbstractFlexible le τ rep P long := by
  obtain ⟨D⟩ := W.routed le match₁ match₂
  exact fun θ => ⟨D.pieces V θ htrans hrod W.packed⟩

theorem Cuts.simple_flexible (s : J → Run b q) (packed : (Cuts.simple s).Packed)
    (V : (Cuts.simple s).Valid tag τ rep P long) (le : Site b q → Site b q → Prop)
    (htrans : ∀ {x y z}, le x y → le y z → le x z)
    (hrod : ∀ x y, Site.follows x y → le x y) :
    AbstractFlexible le τ rep P long :=
  (Cuts.simpleWiring s packed).flexible V le htrans hrod (fun g => g.elim) (fun g => g.elim)

end
end Furedi.Outer.Rewire
