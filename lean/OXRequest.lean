import OXQuantity

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R] [Fintype A] {τ : A → ℕ} {top : R ↪ A} {rep : A → Site b q}

namespace Layout
variable (M : Layout n q b μ)

def layer (τ : A → ℕ) (top : R ↪ A) (rep : A → Site b q) (u j : ℕ) : Sample μ n :=
  (M.mask_flat (fun x => j ≤ weight τ top rep u x)).sample

lemma layer_at (o : Ω) (x : Site b q) (u j : ℕ) :
    (M.layer τ top rep u j).fn o (M.vertex o x) =
      indicator (j ≤ weight τ top rep u x) := by
  change indicator (M.mask (fun x => j ≤ weight τ top rep u x) o (M.vertex o x)) = _
  rw [M.labeled]

lemma layer_zero (o : Ω) (z : Cube n) (u j : ℕ)
    (e : ∀ x : Site b q, x.rank=z.card → weight τ top rep u x < j) :
    (M.layer τ top rep u j).fn o z = 0 := by
  change indicator (M.mask (fun x => j ≤ weight τ top rep u x) o z) = _
  rw [indicator,if_neg]
  rintro ⟨x,rfl,a⟩
  exact not_le.mpr (e x (M.vertex_rank o x).symm) a

lemma many (o : Ω) (x : Site b q) (u : ℕ) :
    counts (fun a : ↥(reserve τ top q u) => M.vertex o (rep a.val)) (M.vertex o x) =
      weight τ top rep u x := by
  unfold counts weight
  congr 1
  apply card_bij (fun a _ => a.val)
  · intro a h
    exact mem_filter.mpr ⟨a.property, M.vertex_inj o (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ => Subtype.ext
  intro a h
  obtain ⟨m,e⟩ := mem_filter.mp h
  exact ⟨⟨a,m⟩, mem_filter.mpr ⟨mem_univ _,congrArg (M.vertex o) e⟩,rfl⟩

end Layout
namespace Tickets
variable (d : Tickets n m h b τ top rep) (M : Layout n q b μ)
include d

lemma split_copies (hu : u∈Ico q m) (o : Ω) :
    counts (fun a : ↥(reserve τ top q u) => M.vertex o (rep a.val)) =
      (M.layer τ top rep u 1).fn o + (M.layer τ top rep u 2).fn o := by
  funext z
  rw [Pi.add_apply]
  by_cases e : z.card ≤ q
  · obtain ⟨x,rfl⟩ := M.onto o _ e
    rw [M.many,M.layer_at,M.layer_at]
    have a := d.twice u hu x
    generalize weight τ top rep u x = j at a ⊢
    obtain rfl|rfl|rfl : j=0 ∨ j=1 ∨ j=2 := by omega
    all_goals norm_num [indicator]
  have h : ∀ x : Site b q, x.rank = z.card → False := by
    intro x eq
    exact e (eq ▸ x.upper)
  rw [M.layer_zero _ _ _ _ (fun x b => (h x b).elim),
    M.layer_zero _ _ _ _ (fun x b => (h x b).elim),add_zero]
  unfold counts
  rw [Nat.cast_eq_zero,card_eq_zero,eq_empty_iff_forall_not_mem]
  intro a p
  have k : M.vertex o (rep a.val) = z := (mem_filter.mp p).2
  exact h (rep a.val) ((M.vertex_rank _ _).symm.trans (congrArg Finset.card k))

lemma sparse (hu : u∈Ico q m) (o : Ω) :
    ShadowPattern u ((M.layer τ top rep u 1).fn o) ((M.layer τ top rep u 2).fn o) := by
  obtain ⟨l,_⟩ := mem_Ico.mp hu
  by_cases a : ∀ x : Site b q, x.rank=u → weight τ top rep u x = 0
  · left
    constructor <;> intro z h b <;> apply M.layer_zero <;> intro x eq <;>
      rw [a x (by omega)] <;> norm_num
  have eq : q=u := by
    by_contra h
    exact a (fun x p => False.elim (by have := x.upper; omega))
  subst u
  obtain l|⟨l,r⟩ := d.special
  · contradiction
  right
  constructor
  · intro z hz hh
    apply M.layer_zero
    intro x eq
    rw [r x (by omega) (by omega)]
    exact zero_lt_one
  intro z hz hh
  apply M.layer_zero
  intro x eq
  rcases hz.eq_or_lt with e|e
  · exact Nat.lt_succ_of_le (l x (eq.trans e))
  rw [r x (by omega) (by omega)]
  decide

end Tickets

end
end Furedi.Outer
