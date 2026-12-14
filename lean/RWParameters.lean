import RWCopies
import FTDefs

/-! Numerical parameters for the medium and high strip reserves. -/
namespace Furedi.Outer.Design
open Finset FiniteTable Rewire
open scoped Classical

variable {h q n m d : ℕ}

structure Reserve (h : ℕ) where
  I : ℕ
  J : ℕ
  K₀ : ℕ
  d₀ : ℕ
  d₁ : ℕ
  C : ℕ → ℕ

namespace Reserve

def middle (h : ℕ) : Reserve h :=
  ⟨h/10,2*h/5,19*h/10,roundUp (9*h) 100,46*h/100,
    cycleLength (roundUp (6*h) 5)⟩

def high (h : ℕ) : Reserve h :=
  ⟨7*h/100,h/4,19*h/10,roundUp (9*h) 100,46*h/100,
    cycleLength (roundUp (13*h) 10)⟩

variable (Y : Reserve h)

def lengths := Icc 1 Y.d₁

/-- The geometric room required by either family of reserves. -/
structure Good (q : ℕ) : Prop where
  pos : 0 < Y.I
  floor : 6 ≤ Y.J
  space : Y.I + 8 ≤ Y.J
  small : Y.J ≤ h
  cut : 0 < Y.d₀
  nonempty : Y.d₀ ≤ Y.d₁
  upper : Y.d₁ < h
  top : Y.I + Y.d₁ ≤ h+1
  rare : Y.J + Y.d₀ ≤ Y.K₀
  fitted : Y.K₀ ≤ q+1
  strips : ∀ d ∈ Y.lengths, d ≤ Y.C d ∧ Y.J + Y.C d ≤ q+1 ∧ Y.C d % d = 1 % d

lemma q_lower (p : Params n m q h) (hh : 40 ≤ h) : 3*h ≤ q := by
  have he := p.near
  have hl := p.low
  have hm := Nat.mul_le_mul_right h hh
  rw [sq] at he
  omega

lemma middle_good (hh : 40 ≤ h) (hq : 3*h ≤ q) : (middle h).Good q := by
  have hr := roundUp_bounds (9*h) (by decide : 0 < 100)
  constructor <;> simp only [middle,lengths,mem_Icc] <;> try omega
  intro d hd
  have ht := middle_cycle hh (d := d) (by omega) (by omega)
  dsimp only at ht
  omega

lemma high_good (hh : 10000 ≤ h) (hq : 3*h ≤ q) : (high h).Good q := by
  have hr := roundUp_bounds (9*h) (by decide : 0 < 100)
  constructor <;> simp only [high,lengths,mem_Icc] <;> try omega
  intro d hd
  have ht := large_cycle hh (d := d) (by omega) (by omega)
  dsimp only at ht
  omega

/-- A periodic length uses d*B donor rods. The receiver family only
appears for main deficits. Rare lengths receive one dedicated strip
per actual supplemental request. -/
def periodic (n : ℕ) (extra : ℕ → ℕ) (d : ℕ) : Prop :=
  Y.d₀ ≤ d ∨ Y.C d * copies n ≤ extra d

instance (n : ℕ) (extra : ℕ → ℕ) (d : ℕ) : Decidable (Y.periodic n extra d) := by
  unfold periodic
  infer_instance

def receivers (n d : ℕ) : ℕ := if Y.d₀ ≤ d then Y.C d * copies n else 0

def donors (n : ℕ) (extra : ℕ → ℕ) (d : ℕ) : ℕ :=
  if Y.periodic n extra d then d * copies n else extra d

def donorLength (n : ℕ) (extra : ℕ → ℕ) (d : ℕ) : ℕ :=
  if Y.periodic n extra d then Y.J + Y.C d else Y.K₀

def reservedExtra (n : ℕ) (extra : ℕ → ℕ) (d : ℕ) : ℕ :=
  if Y.d₀ ≤ d then 0 else min (Y.C d * copies n) (extra d)

lemma reserved_le (n : ℕ) (extra : ℕ → ℕ) (d : ℕ) : Y.reservedExtra n extra d ≤ extra d := by
  unfold reservedExtra
  split
  · exact Nat.zero_le _
  exact min_le_right _ _

end Reserve
end Furedi.Outer.Design
