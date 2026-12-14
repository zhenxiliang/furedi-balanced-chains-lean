import XAFlags
import XASpecial

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R] [Fintype A] {τ : A → ℕ} {top : R ↪ A} {rep : A → Site b q}
    {P : Inner.Pairs ι A} {long : Bool}
namespace ShortTickets
variable (d : ShortTickets n m h b τ top rep) (M : Layout n q b μ)
open Tiny
include d

lemma mid : q∈Ico q m := by
  have a := d.cut
  have b := d.depth
  rw [mem_Ico]
  omega

lemma upper (hu : u∈Ico q m) : u+1≤n/2 := by
  rw [←d.limit]
  exact (mem_Ico.mp hu).2

lemma simple (h₁ : ∀ x,weight τ top rep q x ≤ 1) (o : Ω) :
    counts (fun a : ↥(reserve τ top q q) => M.vertex o (rep a.val)) =
      (M.layer τ top rep q 1).fn o := by
  rw [d.split_copies M d.mid]
  funext z
  rw [Pi.add_apply,M.layer_zero (τ:=τ) (top:=top) (rep:=rep) o z q 2
    (fun x _ => Nat.lt_succ_of_le (h₁ x)),add_zero]

omit d in
lemma only_rank (h₂ : ∀ x : Site b q, x.rank<q → weight τ top rep q x=0)
    (a : ↥(reserve τ top q q)) : (rep a.val).rank=q := by
  rcases (rep a.val).upper.eq_or_lt with v|v
  · exact v
  have z : 0<weight τ top rep q (rep a.val) :=
    card_pos.mpr ⟨a.val,mem_filter.mpr ⟨a.property,rfl⟩⟩
  exact (not_lt.mpr (le_of_eq (h₂ _ v)) z).elim

lemma ratio (h₁ : ∀ x,weight τ top rep q x ≤ 1)
    (h₂ : ∀ x : Site b q, x.rank<q → weight τ top rep q x=0) :
    (M.layer τ top rep q 1).density q = testRate n q := by
  obtain ⟨o,_⟩ := μ.exists_of_pos (A:=fun _ => True) (by rw [prob_const];norm_num)
  have e : avg (lev n q) ((M.layer τ top rep q 1).fn o) =
      (M.layer τ top rep q 1).density q :=
    (M.mask_flat (fun x => 1≤weight τ top rep q x)).avg _ _
  rw [←e,←d.simple M h₁ o,avg_counts_rank]
  have g : (univ.filter fun a : ↥(reserve τ top q q) =>
      (M.vertex o (rep a.val)).card=q) = univ := by
    ext; simp [only_rank h₂]
  rw [g,card_univ,testRate,←d.reserve_size d.mid,Nat.add_sub_cancel_left]

lemma routine (hu : u∈Ico q m) (skip : ∀ x : Site b q,x.rank=u → weight τ top rep u x=0)
    (k : CardTest n m q) {x y : Cube n} (edge : (x,y)∈edges n u) :
    Budget μ (fun o => correction u (n.choose u)
      (counts (fun a : ↥(reserve τ top q u) => M.vertex o (rep a.val))) x y ≤ 1)
      (5*(n:ℝ)^2*risk n) := by
  have v := d.upper hu
  have a := Tiny.regular (M.layer τ top rep u 1) edge v
  have c := Tiny.regular (M.layer τ top rep u 2) edge v
  apply Budget.relax ((a.pair c).map ?_)
  · have p : 0 ≤ (n:ℝ)^2*risk n := by unfold risk;positivity
    linarith only [p]
  intro o b
  rw [d.split_copies M hu,correction_add]
  have f := cost_below v edge b.1 (fun z h => M.layer_zero o z _ _ (by
    intro p hp
    rw [skip p (hp.trans h)];decide))
  have g := cost_below v edge b.2 (fun z h => M.layer_zero o z _ _ (by
    intro p hp
    rw [skip p (hp.trans h)];decide))
  linarith only [f,g,regular_norm k hu]

end ShortTickets

end
end Furedi.Outer
