import RWFastAux

/-!
# A kernel-reducible test for all demand lengths of a leaf

The two sets of cell charges and the two supplemental prefixes are
computed once. Binary search only proposes the cap. Both of its
defining inequalities are checked before the result can be used.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire BooleanExtensions
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

structure Price where
  C : Costs
  A : Aux
  first : ℕ
  unknown : ℕ
  last : ℕ
  loss : ℕ

def bisect (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0,_,u => u
  | k+1,l,u =>
    if u ≤ l then u else
      let m := (l+u)/2
      if p m then bisect p k l m else bisect p k (m+1) u

namespace Price
variable {n m q h nlo nhi X d k : ℕ} {P : Processed} {T : Tables}

def build (T : Tables) (P : Processed) (h nlo nhi : ℕ) : Price :=
  ⟨Costs.build P T,Aux.build P h,minStart h T.high,minUnknown h T.high,maxGoal T.high,
    Middle.loss h nlo nhi⟩

def valid (W : Price) := W.C.valid && W.A.valid

def early (W : Price) (d k : ℕ) : Bool :=
  let x := k+d+8
  x ≤ W.first || (x ≤ W.unknown &&
    W.C.earlyStock.prior x + W.loss ≤ W.C.earlyJobs.prior d + W.A.low.prior (d-1))

def late (W : Price) (d k : ℕ) : Bool :=
  W.last ≤ k || W.C.lateJobs.prior (d+1) + W.A.high.prior d ≤ W.C.lateStock.prior (k+1)

def pick (W : Price) (h d : ℕ) : ℕ :=
  let Y := Reserve.middle h
  bisect (W.late d) 14 (Y.J+(Y.d₀-1)) (h+1)

def check (W : Price) (h d k : ℕ) : Bool :=
  let Y := Reserve.middle h
  Y.J+(Y.d₀-1) ≤ k && k ≤ h+1 && k+d+8 ≤ Y.K₀ && k+d+8 ≤ Y.J+Y.C d &&
    W.early d k && W.late d k

def run (W : Price) (h : ℕ) :=
  W.valid && (List.range (Reserve.middle h).d₁).all (fun i => W.check h (i+1) (W.pick h (i+1)))

lemma early_sound (v : (build T P h nlo nhi).valid) (hd : d ≤ (Reserve.middle h).d₁)
    (ok : (build T P h nlo nhi).early d k) : T.early P h nlo nhi d k := by
  simp only [valid,build,Bool.and_eq_true] at v
  simp only [early,build,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  simp only [Tables.early,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases ok with he|⟨ha,hb⟩
  · exact Or.inl (emptyEarly_of he)
  rw [Costs.stock_before v.1,Costs.jobs_before v.1,Aux.low_sum v.2 (by omega)] at hb
  exact Or.inr ⟨safeEarly_of ha,hb⟩

lemma late_sound (v : (build T P h nlo nhi).valid) (hd : d ≤ (Reserve.middle h).d₁)
    (ok : (build T P h nlo nhi).late d k) : T.late P d k := by
  simp only [valid,build,Bool.and_eq_true] at v
  simp only [late,build,Bool.or_eq_true,decide_eq_true_eq] at ok
  simp only [Tables.late,Bool.or_eq_true,decide_eq_true_eq]
  rcases ok with he|he
  · exact Or.inl (emptyLate_of he)
  rw [Costs.jobs_through v.1,Costs.stock_through v.1,Aux.high_sum v.2 hd] at he
  exact Or.inr he

lemma check_sound (v : (build T P h nlo nhi).valid) (hd : d ≤ (Reserve.middle h).d₁)
    (ok : (build T P h nlo nhi).check h d k) : T.check P h nlo nhi d k := by
  simp only [check,Bool.and_eq_true] at ok
  simp only [Tables.check,Bool.and_eq_true]
  exact ⟨⟨ok.1.1,early_sound v hd ok.1.2⟩,late_sound v hd ok.2⟩

end Price

def Tables.fast (T : Tables) (P : Processed) (h nlo nhi : ℕ) :=
  T.charts P h && (Price.build T P h nlo nhi).run h

def Processed.fast (P : Processed) (h nlo nhi : ℕ) :=
  P.tables.fast P h nlo nhi

variable {n m q h nlo nhi X : ℕ} {P : Processed} {T : Tables}

theorem Tables.fast_sound (ok : T.fast P h nlo nhi) :
    T.certify P h nlo nhi ((Price.build T P h nlo nhi).pick h) := by
  rw [fast,Bool.and_eq_true,Price.run,Bool.and_eq_true,List.all_eq_true] at ok
  rw [certify,Bool.and_eq_true,List.all_eq_true]
  exact ⟨ok.1,fun i hi => Price.check_sound ok.2.1 (List.mem_range.mp hi) (ok.2.2 i hi)⟩

variable {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {F : Flow (Reserve.middle h) A}
    {Z : Axes F}
namespace Processed.Sound
variable (C : P.Sound Z) (D : Domain n h nlo nhi) (s : Sizing n m q h X)

noncomputable def from_fast (ok : P.fast h nlo nhi) : F.Check :=
  C.checked D _ (Tables.fast_sound (T:=P.tables) ok)

include C D s

theorem fast_minimum (ok : P.fast h nlo nhi) : BalancedMin n :=
  s.from_matrix s.middle_setup (C.from_fast D ok)

theorem fast_central (ok : P.fast h nlo nhi)
    (π : ↥(lev n m) ≃ ↥(lev n (m+1))) (hπ : ∀ z, z.val ⊆ (π z).val) :
    Nonempty (Inner.CentralPartition π) :=
  s.from_matrix_central s.middle_setup (C.from_fast D ok) π hπ

end Processed.Sound
end Furedi.Outer.Design.Middle
