import RWDigits
import RWCursor

/-! Four compressed cumulative volume arrays. Each charge is inserted
once, at the appropriate extremal length of its source cell. -/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 900000

structure Costs where
  earlyJobs : Digits
  lateJobs : Digits
  earlyStock : Digits
  lateStock : Digits

namespace Costs

def build (P : Processed) (T : Tables) : Costs :=
  ⟨Digits.pack T.low (fun p => p.d-p.a) (fun p =>
      if p.y ≤ P.low.pop.lo then p.width * (p.c-p.b) else 0),
    Digits.pack T.low (fun p => p.c-p.b) (fun p => p.width * (p.d-p.a)),
    Digits.pack T.high (fun p => p.a) (fun p => p.width * (p.b-p.c)),
    Digits.pack T.high (fun p => p.d) (fun p =>
      if p.y ≤ P.high.pop.lo then p.width * (p.a-p.d) else 0)⟩

def valid (C : Costs) :=
  C.earlyJobs.valid && C.lateJobs.valid && C.earlyStock.valid && C.lateStock.valid

variable {P : Processed} {T : Tables}

lemma jobs_before (v : (build P T).valid) (d : ℕ) :
    (build P T).earlyJobs.prior d = beforeD P.low T.low d := by
  simp only [valid,build,Bool.and_eq_true] at v ⊢
  rw [Digits.prior_eq v.1.1.1,beforeD,cost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  split_ifs <;> simp

lemma jobs_through (v : (build P T).valid) (d : ℕ) :
    (build P T).lateJobs.prior (d+1) = throughD T.low d := by
  simp only [valid,build,Bool.and_eq_true] at v ⊢
  rw [Digits.prior_eq v.1.1.2,throughD,cost]
  simp only [Nat.lt_succ_iff,ite_mul,mul_ite,mul_zero]

lemma stock_before (v : (build P T).valid) (k : ℕ) :
    (build P T).earlyStock.prior k = beforeS T.high k := by
  simp only [valid,build,Bool.and_eq_true] at v ⊢
  rw [Digits.prior_eq v.1.2,beforeS,cost]
  simp only [mul_ite,mul_zero]

lemma stock_through (v : (build P T).valid) (k : ℕ) :
    (build P T).lateStock.prior (k+1) = throughS P.high T.high k := by
  simp only [valid,build,Bool.and_eq_true] at v ⊢
  rw [Digits.prior_eq v.2,throughS,cost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

end Costs

def minStart (h : ℕ) : List Cell → ℕ
  | [] => 3*h+1
  | p::ps => min p.a (minStart h ps)

def minUnknown (h : ℕ) : List Cell → ℕ
  | [] => 3*h+1
  | p::ps => if p.b < 3*h+1 then minUnknown h ps else min p.a (minUnknown h ps)

def maxGoal : List Cell → ℕ
  | [] => 0
  | p::ps => max p.d (maxGoal ps)

lemma emptyEarly_of {h k : ℕ} {ps : List Cell} (e : k ≤ minStart h ps) :
    ps.all (emptyEarly k) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [minStart,le_min_iff] at e
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨decide_eq_true e.1,ih e.2⟩

lemma safeEarly_of {h k : ℕ} {ps : List Cell} (e : k ≤ minUnknown h ps) :
    ps.all (safeEarly h k) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [minUnknown] at e
    rw [List.all_cons,Bool.and_eq_true]
    split at e
    next he => exact ⟨decide_eq_true (fun _ => he),ih e⟩
    rw [le_min_iff] at e
    exact ⟨decide_eq_true (fun he => (not_lt_of_ge e.1 he).elim),ih e.2⟩

lemma emptyLate_of {k : ℕ} {ps : List Cell} (e : maxGoal ps ≤ k) :
    ps.all (emptyLate k) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [maxGoal,max_le_iff] at e
    rw [List.all_cons,Bool.and_eq_true]
    exact ⟨decide_eq_true e.1,ih e.2⟩

end Furedi.Outer.Design.Middle
