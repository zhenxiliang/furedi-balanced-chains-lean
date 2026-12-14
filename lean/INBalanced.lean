import INMatch
import GFinite
import UFinish
import Mathlib.Data.Finset.Sort

/-!
# From unordered chain families to the prescribed balanced lengths

Order each chain by its occupied ranks, then put the longer rows first.
The central inclusion pairs are still present after this reindexing.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Inner

variable {n q h m u r : ℕ} {A ι : Type*} {τ : A → ℕ} {rep : A → Cube n}
    {top : ↥(lev n q) ↪ A} {P : Pairs ι A} {long : Bool}
set_option maxHeartbeats 900000

namespace Decomp
variable {c : A → Finset (Cube n)} (D : Decomp (fun _ => True) c)

include D in
lemma rank_inj (a : A) : Set.InjOn (fun x : Cube n => x.card) (↑(c a) : Set (Cube n)) := by
  intro x hx y hy e
  rcases D.chain a x y hx hy with s|s
  · exact eq_of_subset_of_card_le s e.ge
  exact (eq_of_subset_of_card_le s e.le).symm

include D in
lemma row (a : A) :
    ∃ f : Fin (c a).card ≃ ↥(c a), StrictMono fun i => (f i).val := by
  let S := (c a).image Finset.card
  have hc : S.card = (c a).card := card_image_of_injOn (D.rank_inj a)
  let r : ↥(c a) → ↥S := fun x => ⟨x.val.card,mem_image_of_mem _ x.property⟩
  have bij : Function.Bijective r := by
    apply (Fintype.bijective_iff_injective_and_card r).mpr
    refine ⟨?_,by simp only [Fintype.card_coe,hc]⟩
    intro x y e
    exact Subtype.ext (D.rank_inj a x.property y.property (congrArg Subtype.val e))
  let f := (S.orderIsoOfFin hc).toEquiv.trans (Equiv.ofBijective r bij).symm
  have e (i) : (f i).val.card = ((S.orderIsoOfFin hc) i).val := by
    exact congrArg Subtype.val ((Equiv.ofBijective r bij).apply_symm_apply _)
  refine ⟨f,?_⟩
  intro i j hij
  have lt : (f i).val.card < (f j).val.card := by
    rw [e,e]
    exact (S.orderIsoOfFin hc).strictMono hij
  rcases D.chain a _ _ (f i).property (f j).property with s|s
  · exact lt_of_le_of_ne s (fun h => lt.ne (congrArg Finset.card h))
  exact (not_le_of_gt lt (card_le_card s)).elim

include D in
theorem enumerate :
    ∃ f : (Σ a, Fin (c a).card) ≃ Cube n, ∀ a, StrictMono fun i => f ⟨a,i⟩ := by
  choose e he using D.row
  let f : (Σ a, Fin (c a).card) → Cube n := fun p => (e p.1 p.2).val
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ eq
      change (e a i).val = (e b j).val at eq
      have ab := D.unique a b _ (e a i).property (eq.symm ▸ (e b j).property)
      subst b
      have ij := (e a).injective (Subtype.ext eq)
      rw [ij]
    · intro x
      obtain ⟨a,hx⟩ := D.cover x trivial
      obtain ⟨i,hi⟩ := (e a).surjective ⟨x,hx⟩
      exact ⟨⟨a,i⟩,congrArg Subtype.val hi⟩
  exact ⟨Equiv.ofBijective f hf,he⟩

end Decomp

private lemma align_lengths {I : Type} [Fintype I] (s : I → ℕ)
    (count : Fintype.card I = W n) (mass : ∑ i, s i = 2^n)
    (diff : ∀ i j, s i ≤ s j+1) :
    ∃ e : Fin (W n) ≃ I, ∀ i, Nu n i = s (e i) := by
  have hw : 0 < W n := Nat.choose_pos (Nat.div_le_self _ _)
  have shape (i : I) : s i = 2^n / W n + if 2^n / W n < s i then 1 else 0 := by
    have low : 2^n / W n ≤ s i := by
      by_contra! h
      have b := sum_lt_sum (s:=univ) (f:=s) (g:=fun _ => 2^n / W n)
        (fun j _ => (diff j i).trans h) ⟨i,mem_univ _,h⟩
      rw [mass,sum_const,card_univ,count,smul_eq_mul] at b
      exact not_le_of_gt b (Nat.mul_div_le _ _)
    have high : s i ≤ 2^n / W n + 1 := by
      by_contra h
      have h' := lt_of_not_ge h
      have b := sum_le_sum (s:=univ) (f:=fun _ => 2^n / W n + 1) (g:=s)
        (fun j _ => by have := diff i j;dsimp;omega)
      rw [mass,sum_const,card_univ,count,smul_eq_mul] at b
      exact not_le_of_gt (Nat.lt_mul_div_succ (2^n) hw) b
    split <;> omega
  have c : Fintype.card {i : I // 2^n / W n < s i} = 2^n % W n := by
    rw [Fintype.card_subtype,card_filter]
    have b := (sum_congr (s₁:=univ) rfl (fun i _ => shape i)).symm.trans mass
    rw [sum_add_distrib,sum_const,card_univ,count,smul_eq_mul] at b
    have := Nat.mod_add_div (2^n) (W n)
    omega
  obtain ⟨e,he⟩ := Routed.align (fun i : Fin (W n) => i.val < 2^n % W n)
    (fun i : I => 2^n / W n < s i) (by rw [Fintype.card_fin,count])
    ((Routed.initial_card (Nat.mod_lt _ hw).le).trans c.symm)
  exact ⟨e,fun i => by simpa only [Nu,he] using (shape (e i)).symm⟩

theorem CentralPartition.balanced {π : ↥(lev n m) ≃ ↥(lev n (m+1))}
    (D : CentralPartition π) (hn : n=2*m+1) : BalancedMin n := by
  obtain ⟨f,hf⟩ := D.part.enumerate
  have count : Fintype.card ↥(lev n m) = W n := by
    rw [Fintype.card_coe,lev_card,W,show n/2=m by omega]
  have mass : (∑ i, (D.block i).card) = 2^n := by
    simpa only [Cube,Fintype.card_sigma,Fintype.card_finset,Fintype.card_fin] using
      Fintype.card_congr f
  obtain ⟨e,he⟩ := align_lengths (fun i => (D.block i).card) count mass D.balance
  let g : (Σ i, Fin (Nu n i)) ≃ (Σ a, Fin (D.block a).card) :=
    Equiv.sigmaCongr e fun i => finCongr (he i)
  refine ⟨g.trans f,?_⟩
  intro i d j hdj
  have h := hf (e i)
  exact h (a:=Fin.cast (he i) d) (b:=Fin.cast (he i) j) hdj

theorem balanced_of_steps [Fintype A] (hn : n=2*m+1)
    (hq : q+h=m) (hh : 0<h) (ht : ∀ a, τ a < h)
    (htop : ∀ z, τ (top z) = 0) (hrep : ∀ z, rep (top z) = z.val)
    (steps : ∀ u ∈ Ico q m, Step τ rep top u)
    (F : Flexible q τ rep P long) : BalancedMin n := by
  obtain ⟨π,hπ⟩ := central_matching hn
  obtain ⟨D⟩ := central_of_steps hn hq hh ht htop hrep steps F π hπ
  exact D.balanced hn

end Furedi.Inner
