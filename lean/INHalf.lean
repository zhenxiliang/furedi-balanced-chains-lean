import INOrient

/-! Join each chosen outer segment to its inner chain. The container
representative need not itself belong to the chosen segment. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Inner

variable {n q h m u r : ℕ} {A ι : Type*} {τ : A → ℕ} {rep : A → Cube n}
    {top : ↥(lev n q) ↪ A} {P : Pairs ι A} {long : Bool}
variable {B : Type*} {x y : Cube n} {θ : ι → Bool}
set_option maxHeartbeats 700000

def flip (s : Finset (Cube n)) := s.image fun x => xᶜ

@[simp] lemma mem_flip {s : Finset (Cube n)} : x ∈ flip s ↔ xᶜ ∈ s := by
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rwa [compl_compl]
  exact fun hx => mem_image.mpr ⟨xᶜ,hx,compl_compl _⟩

@[simp] lemma card_flip (s : Finset (Cube n)) : (flip s).card = s.card := by
  apply card_image_of_injOn
  intro x _ y _ e
  simpa only [compl_compl] using congrArg (fun z : Cube n => zᶜ) e

lemma card_complement (x : Cube n) : xᶜ.card = n - x.card := by
  rw [card_compl,Fintype.card_fin]

namespace Decomp
variable {c d : A → Finset (Cube n)} {R S U : Cube n → Prop}

lemma reindex (C : Decomp R c) (e : B ≃ A) : Decomp R (fun b => c (e b)) := by
  refine ⟨fun _ => C.inside _,?_,fun _ _ _ hx hy => e.injective (C.unique _ _ _ hx hy),
    fun _ => C.chain _⟩
  intro x h
  obtain ⟨a,ha⟩ := C.cover x h
  exact ⟨e.symm a,by simpa⟩

lemma dual (hn : n=2*m+1) (C : Decomp (fun x => x.card ≤ m) c) :
    Decomp (fun x => m < x.card) (fun a => flip (c a)) := by
  constructor
  · intro a x hx
    have b := C.inside _ _ (mem_flip.mp hx)
    rw [card_complement] at b
    omega
  · intro x hx
    obtain ⟨a,ha⟩ := C.cover xᶜ (by rw [card_complement];omega)
    exact ⟨a,mem_flip.mpr ha⟩
  · exact fun _ _ _ hx hy => C.unique _ _ _ (mem_flip.mp hx) (mem_flip.mp hy)
  · intro a x y hx hy
    have b := C.chain _ _ _ (mem_flip.mp hx) (mem_flip.mp hy)
    rw [compl_subset_compl,compl_subset_compl] at b
    exact b.symm

lemma join (C : Decomp R c) (D : Decomp S d)
    (union : ∀ x, U x ↔ R x ∨ S x) (disj : ∀ x, R x → ¬S x)
    (cross : ∀ a x y, x ∈ c a → y ∈ d a → x ⊆ y) :
    Decomp U (fun a => c a ∪ d a) := by
  constructor
  · intro a x hx
    rw [union]
    exact (mem_union.mp hx).imp (C.inside _ _) (D.inside _ _)
  · intro x hx
    rcases (union x).mp hx with h|h
    · obtain ⟨a,ha⟩ := C.cover _ h
      exact ⟨a,mem_union_left _ ha⟩
    obtain ⟨a,ha⟩ := D.cover _ h
    exact ⟨a,mem_union_right _ ha⟩
  · intro a b x hx hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact C.unique _ _ _ hx hy
    · exact (disj x (C.inside _ _ hx) (D.inside _ _ hy)).elim
    · exact (disj x (C.inside _ _ hy) (D.inside _ _ hx)).elim
    exact D.unique _ _ _ hx hy
  · intro a x y hx hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact C.chain _ _ _ hx hy
    · exact .inl (cross _ _ _ hx hy)
    · exact .inr (cross _ _ _ hy hx)
    exact D.chain _ _ _ hx hy

lemma join_size (C : Decomp R c) (D : Decomp S d)
    (disj : ∀ x, R x → ¬S x) (a b : A) :
    (c a ∪ d b).card = (c a).card + (d b).card :=
  card_union_of_disjoint (disjoint_left.mpr fun x hx hy =>
    disj x (C.inside _ _ hx) (D.inside _ _ hy))

end Decomp

namespace Band
variable (L : Band q h m τ rep) (C : Pieces q τ rep P long θ)

def half (a : A) := C.block a ∪ L.block a

lemma half_part (hq : q ≤ m) : Decomp (fun x => x.card ≤ m) (L.half C) := by
  apply C.part.join L.part
  · intro x
    omega
  · intro x
    omega
  · exact fun a x y hx hy => (C.below a x hx).trans (L.above a y hy)

lemma half_size (a : A) :
    (L.half C a).card = (C.block a).card + (h-τ a) := by
  rw [half,C.part.join_size L.part (by intros;omega),L.size]

lemma half_end (a : A) : (L.ending a).val ∈ L.half C a :=
  mem_union_right _ (L.ending_mem a)

lemma half_le (hq : q ≤ m) {a : A} (hx : x ∈ L.half C a) : x ⊆ (L.ending a).val := by
  have D := L.half_part C hq
  rcases D.chain _ _ _ hx (L.half_end C a) with e|e
  · exact e
  exact le_of_eq (eq_of_subset_of_card_le e
    ((D.inside _ _ hx).trans_eq (in_lev.mp (L.ending a).property).symm)).symm

lemma half_shape {H : ι → A} (ht : ∀ a, τ a < h) (hH : P.Selects H)
    (O : Pieces q τ rep P long (P.flags long H)) (a : A) :
    (L.half O a).card = h + (if long then 1 else 0) ∨
      ((L.half O a).card = h + (if long then 0 else 1) ∧ ∃ i, H i = a) := by
  rw [L.half_size]
  have t := ht a
  rcases O.shape hH a with e|⟨e,i,hi⟩
  · exact .inl (by omega)
  exact .inr ⟨by omega,i,hi⟩

end Band

end Furedi.Inner
