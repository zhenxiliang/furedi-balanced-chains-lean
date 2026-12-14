import RWPad

/-!
# Charges for the two alternatives at small lengths

For a periodic supply the possible charge is dB. A rare length uses
at most cB dedicated strips. We charge all rare lengths together at K₀
and all periodic supplies separately. Both alternatives are enclosed by
the same interval expressions without having to decide the branch.
-/
namespace Furedi.Outer.Design.Middle
open Finset Rewire
set_option maxHeartbeats 1200000

variable {n m q h nlo nhi d : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U}

def gather (h : ℕ) (f : ℕ → Band) :=
  Band.total (fun k => f (k+1)) (Reserve.middle h).d₁

lemma gather_holds {f : ℕ → Band} {g : ℕ → ℕ}
    (H : ∀ d ∈ (Reserve.middle h).lengths, (f d).Holds n (g d)) :
    (gather h f).Holds n (∑ d ∈ (Reserve.middle h).lengths, g d) := by
  rw [Reserve.lengths,← Nat.Ico_succ_right,sum_Ico_eq_sum_range,
    show (Reserve.middle h).d₁.succ-1 = (Reserve.middle h).d₁ by omega]
  exact Band.total_holds (fun k hk => by
    rw [Nat.add_comm 1]
    exact H (k+1) (mem_Icc.mpr ⟨Nat.succ_pos _,hk⟩))

def receiverBand (h nlo nhi d : ℕ) : Band :=
  let Y := Reserve.middle h
  if Y.d₀ ≤ d then pad nlo nhi (Y.C d) else 0

def donorBand (h nlo nhi d : ℕ) : Band :=
  if (Reserve.middle h).d₀ ≤ d then pad nlo nhi d else (pad nlo nhi d).optional

def rareBand (h nlo nhi : ℕ) : Band := (pad nlo nhi (spec h)).optional

def select (p : Bool) (I : Band) : Band := if p then I else 0

lemma select_holds {I : Band} {x : ℕ} (p : Bool) (H : I.Holds n x) :
    (select p I).Holds n (if p then x else 0) := by
  cases p
  · exact Band.zero _
  exact H

def receiversAt (h nlo nhi : ℕ) (f : ℕ → Bool) (u : ℕ → ℕ) : Band :=
  gather h (fun d => select (f (u d)) (receiverBand h nlo nhi d))

def donorsAt (h nlo nhi : ℕ) (f : ℕ → Bool) (v : ℕ → ℕ) (w : ℕ) : Band :=
  gather h (fun d => select (f (v d)) (donorBand h nlo nhi d)) +
    select (f w) (rareBand h nlo nhi)

structure Adjust where
  adjLow : Band
  adjHigh : Band
  adjPos : Band
  deriving Repr, DecidableEq

def collect (h nlo nhi : ℕ) (f : ℕ → Bool) : Adjust :=
  let Y := Reserve.middle h
  ⟨receiversAt h nlo nhi f (fun _ => Y.I),
    donorsAt h nlo nhi f (fun d => Y.J+Y.C d) Y.K₀,
    receiversAt h nlo nhi f (fun d => Y.I+d) +
      donorsAt h nlo nhi f (fun _ => Y.J) Y.J⟩

def adjust (h nlo nhi i : ℕ) := collect h nlo nhi (fun j => j == i)
def adjustSum (h nlo nhi k : ℕ) := collect h nlo nhi (fun j => decide (j < k))

noncomputable section

def rareCount (A : Book n m q h long M U) :=
  ∑ d ∈ (Reserve.middle h).lengths, (Reserve.middle h).rare A d

def lowAt (_A : Book n m q h long M U) (i : ℕ) :=
  ∑ d ∈ (Reserve.middle h).lengths, if (Reserve.middle h).I = i then
    (Reserve.middle h).receivers n d else 0

def highAt (A : Book n m q h long M U) (i : ℕ) :=
  let Y := Reserve.middle h
  ∑ d ∈ Y.lengths, if Y.donorLength n A.additions d = i then Y.donors n A.additions d else 0

lemma low_add_high (A : Book n m q h long M U) (i : ℕ) :
    lowAt A i + highAt A i = (Reserve.middle h).reservedRows A i := by
  rw [Reserve.reservedRows,sum_add_distrib]
  rfl

namespace Domain
variable (D : Domain n h nlo nhi)
include D

lemma rare_le_spec (A : Book n m q h long M U) : rareCount A ≤ spec h * copies n := by
  let Y := Reserve.middle h
  have he : rareCount A = ∑ d ∈ Icc 1 (Y.d₀-1), Y.rare A d := by
    symm
    apply sum_subset (fun _ hd => D.rare_le hd)
    intro d hd he
    have hl := (mem_Icc.mp hd).1
    have hp : Y.d₀ ≤ d := by rw [mem_Icc] at he; dsimp only [Y]; omega
    exact if_pos (Or.inl hp)
  rw [he,spec,positiveSum_eq,sum_mul]
  exact sum_le_sum (fun d _ => Y.rare_bound A d)

lemma rare_holds (A : Book n m q h long M U) :
    (rareBand h nlo nhi).Holds n (rareCount A) :=
  D.pad_spec.optional (D.rare_le_spec A)

lemma receiver_holds (hd : d ∈ (Reserve.middle h).lengths) :
    (receiverBand h nlo nhi d).Holds n ((Reserve.middle h).receivers n d) := by
  simp only [receiverBand,Reserve.receivers]
  split
  · exact D.pad_c hd
  exact Band.zero _

lemma donor_holds (A : Book n m q h long M U) (hd : d ∈ (Reserve.middle h).lengths) :
    (donorBand h nlo nhi d).Holds n
      (if (Reserve.middle h).periodic n A.additions d then d*copies n else 0) := by
  rw [donorBand]
  split
  next he =>
    have hp : (Reserve.middle h).periodic n A.additions d := Or.inl he
    rw [if_pos hp]
    exact D.pad_d hd
  exact (D.pad_d hd).optional (by split <;> omega)

lemma receivers_holds (f : ℕ → Bool) (u : ℕ → ℕ) :
    (receiversAt h nlo nhi f u).Holds n
      (∑ d ∈ (Reserve.middle h).lengths,
        if f (u d) then (Reserve.middle h).receivers n d else 0) :=
  gather_holds (fun _ hd => select_holds _ (D.receiver_holds hd))

lemma donors_holds (A : Book n m q h long M U) (f : ℕ → Bool) (v : ℕ → ℕ) (w : ℕ) :
    (donorsAt h nlo nhi f v w).Holds n
      (∑ d ∈ (Reserve.middle h).lengths,
        if f (if (Reserve.middle h).periodic n A.additions d then v d else w)
        then (Reserve.middle h).donors n A.additions d else 0) := by
  let Y := Reserve.middle h
  let regular : ℕ → ℕ := fun d => if f (v d) then
    if Y.periodic n A.additions d then d*copies n else 0 else 0
  have he : (gather h (fun d => select (f (v d)) (donorBand h nlo nhi d))).Holds n
      (∑ d ∈ Y.lengths, regular d) :=
    gather_holds (fun _ hd => select_holds _ (D.donor_holds A hd))
  have hl := he.add (select_holds (f w) (D.rare_holds A))
  suffices eq : (∑ d ∈ Y.lengths, regular d) + (if f w then rareCount A else 0) =
      ∑ d ∈ Y.lengths,
        if f (if Y.periodic n A.additions d then v d else w)
        then Y.donors n A.additions d else 0 by
    rw [← eq]
    exact hl
  have hw : (if f w then rareCount A else 0) =
      ∑ d ∈ Y.lengths, if f w then Y.rare A d else 0 := by
    rw [sum_ite_irrel,sum_const_zero]
    rfl
  rw [hw,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  simp only [regular,Reserve.rare,Reserve.donors]
  split_ifs <;> omega

end Domain
end
end Furedi.Outer.Design.Middle
