import XAMasks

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

lemma extra_top (h₁ : ∀ x,weight τ top rep q x ≤ 1)
    (h₂ : ∀ x : Site b q, x.rank<q → weight τ top rep q x=0)
    (k : CardTest n m q) {x y : Cube n} (edge : (x,y)∈edges n q) :
    Budget μ (fun o => correction q (n.choose q)
      (counts (fun a : ↥(reserve τ top q q) => M.vertex o (rep a.val))) x y ≤ 1)
      (5*(n:ℝ)^2*risk n) := by
  have v := d.upper d.mid
  have e₁ := Tiny.regular (M.layer τ top rep q 1) edge v
  have e₂ := (M.layer τ top rep q 1).cyl q
  rw [d.ratio M h₁ h₂] at e₂
  have g := guard k v edge e₂
  apply Budget.relax ((e₁.pair g).map ?_)
  · have lo : (1:ℝ)≤n := by exact_mod_cast show 1≤n by have := d.dim;omega
    have w : 1≤(n:ℝ)^2 := by nlinarith
    have r : 0≤risk n := (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_right w r,r]
  intro o e
  rw [d.simple M h₁ o]
  have f := cost_only v edge e.1
    (fun z h => M.layer_zero o z _ _ (by
      intro t ht;rw [h₂ t (ht.trans_lt h)];decide))
    (unit_values _ _) e.2
  linarith only [f,special_top k]

lemma budget (k : CardTest n m q) (hu : u∈Ico q m) {x y : Cube n} (edge : (x,y)∈edges n u) :
    Budget μ (fun o => correction u (n.choose u)
      (counts (fun a : ↥(reserve τ top q u) => M.vertex o (rep a.val))) x y ≤ 1)
      (5*(n:ℝ)^2*risk n) := by
  rcases (mem_Ico.mp hu).1.eq_or_lt with rfl|h
  · rcases d.special with a|⟨b,c⟩
    · exact d.routine M hu a k edge
    exact d.extra_top M b c k edge
  exact d.routine M hu (fun v e => False.elim
    (not_lt.mpr v.upper (h.trans_eq e.symm))) k edge

lemma exists_steps (k : CardTest n m q) : ∃ o, ∀ u∈Ico q m,
    Inner.Step τ (M.vertex o ∘ rep) (d.lead M o) u := by
  have all : Budget μ (fun o => ∀ u ∈ Ico q m,∀ e∈edges n u, correction u (n.choose u)
      (counts (fun a : ↥(reserve τ top q u) => M.vertex o (rep a.val))) e.1 e.2 ≤ 1)
      ((2:ℝ)^n*n*(5*n^2*risk n)) := by
    apply all_edges (E:=fun u x y o => correction u (n.choose u) (counts
      (fun a : ↥(reserve τ top q u) => M.vertex o (rep a.val))) x y ≤ 1) _
      (by unfold risk;positivity)
    · exact fun u e f t => d.budget M k e t
    intro u v
    have := d.upper v;omega
  obtain ⟨o,h⟩ := (all.relax (failure_small d.dim)).obtain (by norm_num)
  refine ⟨o,fun u v => ?_⟩
  unfold Inner.Step
  rw [d.extra]
  have t := d.upper v
  refine shadow_perfect (by omega) ?_ (d.reserve_size v) (h u v)
  intro a
  rw [Function.comp_apply,M.vertex_rank]
  exact (rep a.val).upper.trans (mem_Ico.mp v).1

theorem central (ok : CardTest n m q) (f : ∀ le : Site b q → Site b q → Prop,
    (∀ {x y z},le x y → le y z → le x z) → (∀ x y,Site.follows x y → le x y) →
      AbstractFlexible le τ rep P long)
    (midMatch : Row n m ≃ Row n (m+1)) (sub : ∀ z,z.val ⊆ (midMatch z).val) :
    Nonempty (Inner.CentralPartition midMatch) := by
  obtain ⟨Ω,F,μ,⟨G⟩⟩ := d.inv.layout le_rfl
  obtain ⟨o,e⟩ := d.exists_steps G ok
  have p := f (Tickets.LayoutOrder G o)
    (fun α β => Subset.trans α β) (G.monotone o)
  have t := p.realize (G.vertex o) (G.vertex_inj o)
    (q:=q) (fun a => by rw [G.vertex_rank];exact a.upper) (G.onto o)
    (fun _ _ r => r)
  exact Inner.central_of_steps d.odd d.cut d.depth d.kind (fun _ => d.zero _)
    (d.head_position G o) e t midMatch sub

end ShortTickets

end
end Furedi.Outer
