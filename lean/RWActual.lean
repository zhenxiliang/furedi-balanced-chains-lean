import RWVolumes

/-!
# Raw positions of the integer design

Each matrix entry, regular receiver class and donor class is expanded
by a finite copy index. The left-over supplemental slots and reserved
supplemental slots are expanded separately. No labels have been tied
to actual slots yet.
-/
namespace Furedi.Outer.Design
open Finset FiniteTable Rewire
open scoped Classical
noncomputable section

variable {n m q h : ℕ} {long : Bool} {M U : Type} [Fintype M] [Fintype U]
    {A : Book n m q h long M U} {Y : Reserve h}

namespace Reserve
variable (Y : Reserve h) (A : Book n m q h long M U)

abbrev Receiver (n : ℕ) := Σ d : ↥Y.lengths, Fin (Y.receivers n d.val)
abbrev Donor := Σ d : ↥Y.lengths, Fin (Y.donors n A.additions d.val)
abbrev Spare := Σ d : Fin (Y.d₁+1), Fin (Y.left A d.val)
abbrev Held := Σ d : ↥Y.lengths, Fin (Y.reservedExtra n A.additions d.val)
abbrev Supplement := Y.Spare A ⊕ Y.Held A

def extraLen : Y.Supplement A → ℕ
  | .inl t => t.1.val
  | .inr t => t.1.val

def extraPhase : Y.Supplement A → ℕ
  | .inl _ => 0
  | .inr t => t.1.val

lemma sum_receivers (n : ℕ) (f : ℕ → ℕ) :
    ∑ t : Y.Receiver n, f t.1.val = ∑ d ∈ Y.lengths, Y.receivers n d * f d := by
  rw [Fintype.sum_sigma,← sum_attach Y.lengths]
  simp

lemma sum_donors (f : ℕ → ℕ) :
    ∑ t : Y.Donor A, f t.1.val = ∑ d ∈ Y.lengths, Y.donors n A.additions d * f d := by
  rw [Fintype.sum_sigma,← sum_attach Y.lengths]
  simp

lemma sum_spare (f : ℕ → ℕ) :
    ∑ t : Y.Spare A, f t.1.val = ∑ d ∈ range (Y.d₁+1), Y.left A d * f d := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  simp

lemma sum_held (f : ℕ → ℕ) :
    ∑ t : Y.Held A, f t.1.val = ∑ d ∈ Y.lengths, Y.reservedExtra n A.additions d * f d := by
  rw [Fintype.sum_sigma,← sum_attach Y.lengths]
  simp

lemma sum_supplement (f : ℕ → ℕ → ℕ) :
    ∑ t, f (Y.extraLen A t) (Y.extraPhase A t) =
      (∑ d ∈ range (Y.d₁+1), Y.left A d * f d 0) +
      ∑ d ∈ Y.lengths, Y.reservedExtra n A.additions d * f d d := by
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Y.sum_spare A (fun d => f d 0)) (Y.sum_held A (fun d => f d d))

end Reserve

namespace Flow
variable (F : Flow Y A)

abbrev Ordinary := Σ i : Fin (q+2), Σ l : Fin (h+2), Fin (F.flow i.val l.val)
abbrev Rod := F.Ordinary ⊕ (Y.Receiver n ⊕ Y.Donor A)
abbrev Job := F.Rod ⊕ Y.Supplement A
abbrev Strip := F.Rod × Bool

def orig : F.Rod → ℕ
  | .inl r => r.1.val
  | .inr (.inl _) => Y.I
  | .inr (.inr t) => Y.donorLength n A.additions t.1.val

def goal : F.Rod → ℕ
  | .inl r => r.2.1.val
  | .inr (.inl t) => Y.I+t.1.val
  | .inr (.inr _) => Y.J

def pin : F.Rod → ℕ
  | .inr (.inr t) => Y.pin A t.1.val
  | _ => 0

def recv : F.Rod → ℕ
  | .inr (.inl t) => t.1.val
  | _ => 0

def give : F.Rod → ℕ
  | .inr (.inr t) => t.1.val
  | _ => 0

def jobPhase : F.Job → ℕ := Sum.elim F.recv (Y.extraPhase A)

def stockPhase (s : F.Strip) : ℕ := if s.2 then 0 else F.give s.1

def credit (r : F.Rod) := F.goal r - F.orig r
def depth (r : F.Rod) := min (F.orig r) (F.goal r)

def demand : F.Job → ℕ := Sum.elim F.credit (Y.extraLen A)

def start (s : F.Strip) := F.depth s.1 + if s.2 then F.pin s.1 else 0
def size (s : F.Strip) := if s.2 then F.orig s.1 - F.start s else F.pin s.1
def key (s : F.Strip) := pos (F.orig s.1) (F.start s)

lemma sum_ordinary (f : ℕ → ℕ → ℕ) :
    ∑ t : F.Ordinary, f t.1.val t.2.1.val =
      ∑ i ∈ range (q+2), ∑ l ∈ range (h+2), F.flow i l * f i l := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  simp

lemma sum_rods (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ r, f (F.orig r) (F.goal r) (F.pin r) (F.recv r) (F.give r) =
      (∑ i ∈ range (q+2), ∑ l ∈ range (h+2), F.flow i l * f i l 0 0 0) +
      ((∑ d ∈ Y.lengths, Y.receivers n d * f Y.I (Y.I+d) 0 d 0) +
       ∑ d ∈ Y.lengths, Y.donors n A.additions d *
         f (Y.donorLength n A.additions d) Y.J (Y.pin A d) 0 d) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (F.sum_ordinary (fun i l => f i l 0 0 0))
    (congrArg₂ (· + ·) (Y.sum_receivers n (fun d => f Y.I (Y.I+d) 0 d 0))
      (Y.sum_donors A (fun d => f (Y.donorLength n A.additions d) Y.J (Y.pin A d) 0 d)))

end Flow
end
end Furedi.Outer.Design
