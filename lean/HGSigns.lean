import HGPositions
import HGRounding

/-!
# Local sign tests imply a single interval of excess targets

Zeros may be assigned to either adjacent region. Only one-sided
propagation at a possible change of sign has to be verified.
-/
open Finset BooleanExtensions
open scoped Classical
noncomputable section
namespace Furedi.Outer.Design
open FiniteTable Rewire

variable {n m q h X t u i j k : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {a b l : ℕ} {A : Book n m q h long M U} {Y : Reserve h}

structure SignTest (A : Book n m q h long M U) : Prop where
  center : rods n q (h/2) < A.targets (h/2)
  up : ∀ i, 2 ≤ i → i < h/2 → rods n q i < A.targets i →
    rods n q (i+1) < A.targets (i+1)
  down : ∀ i, h/2 ≤ i → i ≤ h → A.targets i ≤ rods n q i →
    A.targets (i+1) ≤ rods n q (i+1)

namespace SignTest
section Propagation
variable (S : SignTest A)
include S

lemma propagate_left (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ h/2)
    (e : rods n q i < A.targets i) : rods n q j < A.targets j := by
  induction j, hij using Nat.le_induction with
  | base => exact e
  | succ j _ ih => exact S.up j (by omega) (by omega) (ih (by omega))

lemma propagate_right (hi : h/2 ≤ i) (hij : i ≤ j) (hj : j ≤ h+1)
    (e : A.targets i ≤ rods n q i) : A.targets j ≤ rods n q j := by
  induction j, hij using Nat.le_induction with
  | base => exact e
  | succ j _ ih => exact S.down j (by omega) (by omega) (ih (by omega))

end Propagation
variable {D : Base n m q h X long} (S : SignTest D.book)
include S

theorem turns : ∃ a b, 1 ≤ a ∧ a < h/2 ∧ h/2 ≤ b ∧ b ≤ h+1 ∧ Turns D.book a b := by
  have hh := D.height
  let L := (Icc 1 (h/2)).filter fun i => D.book.targets i ≤ rods n q i
  let H := (Icc (h/2) (h+1)).filter fun i => rods n q i < D.book.targets i
  have hl : L.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,
    by rw [D.targets,D.main_one,D.rods_one]⟩⟩
  have hu : H.Nonempty := ⟨h/2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,S.center⟩⟩
  let a := L.max' hl
  let b := H.max' hu
  have ca : a ∈ L := max'_mem _ _
  have cb : b ∈ H := max'_mem _ _
  obtain ⟨ca,da⟩ := mem_filter.mp ca
  obtain ⟨cb,db⟩ := mem_filter.mp cb
  rw [mem_Icc] at ca cb
  have la : a < h/2 := lt_of_le_of_ne ca.2 (by intro e; rw [e] at da;exact not_le_of_gt S.center da)
  refine ⟨a,b,ca.1,la,cb.1,cb.2,by omega,?_,?_,?_⟩
  · intro i hi
    rcases lt_or_ge i 2 with e|e
    · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · rw [D.targets,D.main_start,rods_zero]
      rw [D.targets,D.main_one,D.rods_one]
    exact le_of_not_gt fun g => not_le_of_gt (S.propagate_left e hi ca.2 g) da
  · intro i h₁ h₂
    rcases le_total i (h/2) with h|h
    · by_contra! v
      have e : i ∈ L := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,v.le⟩
      exact not_le_of_gt h₁ (le_max' L i e)
    by_contra! v
    exact not_le_of_gt db (S.propagate_right h h₂ cb.2 v.le)
  · intro i hi
    by_cases u : i ≤ h+1
    · by_contra! v
      have e : i ∈ H := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u⟩,v⟩
      exact not_le_of_gt hi (le_max' H i e)
    rw [D.targets,D.main_end (by omega)]
    exact Nat.zero_le _

end SignTest

namespace Base
variable (D : Base n m q h X long)

lemma mix_positive (hi : 2 ≤ i) (e : (rods n q i:ℝ)+2 ≤ targetMix n q h X long i) :
    rods n q i < D.book.targets i := by
  have a := (abs_lt.mp (D.target_error hi)).1
  exact_mod_cast (show (rods n q i:ℝ) < D.book.targets i by linarith only [a,e])

lemma mix_negative (hi : 2 ≤ i) (e : targetMix n q h X long i + 2 ≤ rods n q i) :
    D.book.targets i < rods n q i := by
  have a := (abs_lt.mp (D.target_error hi)).2
  exact_mod_cast (show (D.book.targets i:ℝ) < rods n q i by linarith only [a,e])

theorem sign_test
    (center : (rods n q (h/2):ℝ)+2 ≤ targetMix n q h X long (h/2))
    (up : ∀ i, 2 ≤ i → i < h/2 →
      (rods n q i:ℝ) < targetMix n q h X long i + 2 →
      targetMix n q h X long (i+1) < rods n q (i+1) + (2:ℝ) →
      4 ≤ (targetMix n q h X long (i+1) - targetMix n q h X long i) +
        ((rods n q i:ℝ) - rods n q (i+1)))
    (down : ∀ i, h/2 ≤ i → i ≤ h →
      targetMix n q h X long i < (rods n q i:ℝ) + 2 →
      (rods n q (i+1):ℝ) < targetMix n q h X long (i+1) + 2 →
      (targetMix n q h X long (i+1) - targetMix n q h X long i) +
        ((rods n q i:ℝ) - rods n q (i+1)) ≤ -4) : SignTest D.book := by
  have hh := D.height
  refine ⟨D.mix_positive (by omega) center,?_,?_⟩
  · intro i hi h a
    by_contra! b
    have u := up i hi h (lt_of_not_ge (fun e => not_le_of_gt a (D.mix_negative hi e).le))
      (lt_of_not_ge (fun e => not_le_of_gt (D.mix_positive (by omega) e) b))
    have c : (rods n q i:ℝ) < D.book.targets i := by exact_mod_cast a
    have d : (D.book.targets (i+1):ℝ) ≤ rods n q (i+1) := by exact_mod_cast b
    linarith only [u,c,d,(abs_lt.mp (D.step_error hi)).1]
  intro i hi h a
  by_contra! b
  have y : 2 ≤ i := by omega
  have u := down i hi h (lt_of_not_ge (fun e => not_le_of_gt (D.mix_positive y e) a))
    (lt_of_not_ge (fun e => not_le_of_gt b (D.mix_negative (by omega) e).le))
  have c : (D.book.targets i:ℝ) ≤ rods n q i := by exact_mod_cast a
  have d : (rods n q (i+1):ℝ) < D.book.targets (i+1) := by exact_mod_cast b
  linarith only [u,c,d,(abs_lt.mp (D.step_error y)).2]

end Base

end Furedi.Outer.Design
