import RWMasses

/-!
# Periodic phases and the rare-length alternative

A nonperiodic positive phase is made of equally sized slots on both
sides. Their start coordinates are congruent modulo that size, so each
rare supplement is placed entirely on its own strip.
-/
namespace Furedi.Outer.Design.Flow.Data
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {n m q h d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h} {F : Flow Y A}
    (D : F.Data) {j : F.Job} {s : F.Strip}

include D in
lemma copies_pos : 0 < copies n := by
  have he := copies_enough (n := n) (by have := D.params.dim; omega)
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,zero_mul] at he
  have := ExactFlow.width_pos n
  omega

lemma phase_job (hd : 0 < d) (hj : D.jobs.phase j = d) : D.plan.need j = d := by
  rw [D.need,F.reserved_job (hd.trans_eq hj.symm)]
  exact hj

lemma phase_stock (hd : 0 < d) (hs : D.stock.phase s = d) :
    (D.plan.strip s).len = Y.pin A d ∧ (D.plan.strip s).depth = Y.J := by
  have h := F.reserved_stock (s := s) (hd.trans_eq hs.symm) D.good
  change F.stockPhase s = d at hs
  rw [hs] at h
  rw [D.start,D.size]
  exact h

lemma period (hd : d ∈ Y.lengths) (hp : Y.periodic n A.additions d) :
    PeriodTest D.blocks (D.jobs.offset d) d (Y.C d) (copies n) := by
  have h := (mem_Icc.mp hd).1
  have hg := D.good.strips d hd
  have hc : 0 < Y.C d := h.trans hg.1
  refine ⟨hg.1,hg.2.2,?_,?_⟩
  · rw [D.offsets]
    apply D.stock.uniform (Nat.mul_pos D.copies_pos h) hc (D.stock_reserved hd hp)
    intro s hs
    exact (D.phase_stock h hs).1.trans (if_pos hp)
  exact D.jobs.uniform (Nat.mul_pos D.copies_pos hc) h (D.jobs_reserved hd hp)
    (fun _ => D.phase_job h)

lemma main_test (hd : d ∈ Y.lengths) (hl : Y.d₀ ≤ d) :
    MainTest D.blocks (D.jobs.offset d) d (Y.C d) (copies n) := by
  intro j hx
  have hp : Y.periodic n A.additions d := Or.inl hl
  have he : F.jobPhase j = d := D.jobs.location (D.jobs_reserved hd hp) hx
  exact F.reserved_head ((mem_Icc.mp hd).1.trans_eq he.symm) (hl.trans_eq he.symm) D

lemma rare_aligned (hd : 0 < d) (hp : ¬Y.periodic n A.additions d)
    (hj : F.jobPhase j = d) (hs : F.stockPhase s = d) :
    D.blocks.aligned j s := by
  have hj' : ∀ i, D.jobs.phase i = d → D.plan.need i = d := fun _ => D.phase_job hd
  have hs' : ∀ k, D.stock.phase k = d → (D.plan.strip k).len = d :=
    fun _ h => (D.phase_stock hd h).1.trans (if_neg hp)
  have h₁ := D.jobs.start_mod j d hj (d := d) (fun i he => by rw [hj' i he]; apply dvd_mul_left)
  have h₂ := D.stock.start_mod s d hs (d := d) (fun k he => by rw [hs' k he]; apply dvd_mul_left)
  rw [D.offsets] at h₁
  unfold Blocks.aligned
  rw [hj' j hj,hs' s hs]
  exact ⟨h₁.trans h₂.symm,rfl⟩

include D in
lemma tiny_phase (hd : d ∈ Y.lengths) (hp : ¬Y.periodic n A.additions d)
    (hj : F.demand j = d) : F.jobPhase j = d := by
  have hd₀ : d < Y.d₀ := Nat.lt_of_not_ge (fun h => hp (Or.inl h))
  have hd₁ := (mem_Icc.mp hd).1
  rcases j with (i|(t|t))|(t|t)
  · change i.2.1.val - i.1.val = d at hj
    have he := D.check.low i.1.val i.1.isLt i.2.1.val i.2.1.isLt
      (Nat.zero_lt_of_lt i.2.2.isLt) (by omega)
    omega
  · change Y.I + t.1.val - Y.I = d at hj
    change t.1.val = d
    omega
  · have he := Reserve.pin_fits D.good A t.1.val
    change Y.J - Y.donorLength n A.additions t.1.val = d at hj
    omega
  · change t.1.val = d at hj
    have hl := Nat.zero_lt_of_lt t.2.isLt
    rw [hj,Reserve.left,Reserve.pick,if_pos hd,Reserve.reservedExtra,if_neg (not_le_of_gt hd₀)] at hl
    have := Nat.lt_of_not_ge (fun h => hp (Or.inr h))
    omega
  exact hj

lemma dedicated (hd : d ∈ Y.lengths) (hp : ¬Y.periodic n A.additions d) :
    DedicatedTest D.blocks d := by
  intro j s hj hc
  rw [D.need] at hj
  have he := D.tiny_phase hd hp hj
  exact D.rare_aligned (mem_Icc.mp hd).1 hp he ((D.same_phase hc).symm.trans he)

end
end Furedi.Outer.Design.Flow.Data
