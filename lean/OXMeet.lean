import OXEdges

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R] {K : Type} [Fintype K] {l g : K ↪ Site b q}
    (M : Layout n q b μ)

lemma jump_success (ok : Jump n l g) :
    Budget μ (fun o => ∃ σ : Equiv.Perm K, ∀ i, Tickets.LayoutOrder M o (l i) (g (σ i)))
      (2*farFee n) := by
  obtain ⟨_,u,hu,H⟩ := ok
  rcases H with ⟨z,lo,hi,sz⟩|⟨r,t,a,k,lo,hi,sz,p⟩
  · let low := many_ranks (M.marked l) (M.endpoint l) z sz (M.marks_low l)
      (fun o i => by rw [M.endpoint_rank];exact lo i)
    let high := many_ranks (M.marked g).dual (fun o i => (M.endpoint g o i)ᶜ)
      z.dual sz (M.marks_high g) (fun o i => by
        dsimp only
        rw [cube_compl_card,M.endpoint_rank]
        have := hi i
        have h := cube_card_le (M.endpoint g o i)
        rw [M.endpoint_rank] at h
        omega)
    let task : FarTask μ n K K := ⟨M.endpoint l,M.endpoint g,u,hu,1/2,1/2,
      by norm_num,rfl,low,high⟩
    exact task.budget
  let low := EndSample.single (M.marked l).sample (M.endpoint l) hu a
    (fun o i => by rw [M.endpoint_rank];exact lo i)
    sz (M.marks_low l) ((M.marked l).avg r)
  let high := EndSample.single (M.marked g).dual.sample
    (fun o i => (M.endpoint g o i)ᶜ)
    (show n-(u+1)<n by omega) (show n-t≤n-(u+1) by omega)
    (fun o i => by dsimp only;rw [cube_compl_card,M.endpoint_rank,hi])
    sz (M.marks_high g) ((M.marked g).dual.avg (n-t))
  let task : FarTask μ n K K := ⟨M.endpoint l,M.endpoint g,u,hu,_,_,p,rfl,low,high⟩
  exact task.budget

variable {G : Type} [Fintype G] {V : G → Type} [∀ i,Fintype (V i)]

lemma joined_budget (low high : ∀ i,V i ↪ Site b q)
    (jumps : ∀ i,Jump n (low i) (high i)) (size : Fintype.card G ≤ n^3) :
    Budget μ (fun o => Joined (Tickets.LayoutOrder M o) low high) (6/5000) := by
  rcases isEmpty_or_nonempty G with e|i
  · exact Budget.pure (fun _ g => isEmptyElim g) (by norm_num)
  let P (j : G) (o : Ω) := ∃ σ : Equiv.Perm (V j), ∀ k,
    Tickets.LayoutOrder M o (low j k) (high j (σ k))
  refine ((repeated (s:=univ) (E:=P) (x:=2*farFee n)
    (fun j _ => jump_success M (jumps j))).map
      (fun _ h j => h j (mem_univ j))).relax ?_
  rw [card_univ]
  refine (mul_le_mul_of_nonneg_right ?_ (show 0≤2*farFee n by unfold farFee farCost;positivity)).trans
    (small_fee (jumps (Classical.choice i)).1)
  exact_mod_cast size

end
end Furedi.Outer
