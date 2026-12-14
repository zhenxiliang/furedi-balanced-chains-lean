import ProbLocal

/-! Prescribed block sizes and the independent reference law for local tests. -/
namespace Furedi.Rnd
open Finset TestRounding
open scoped Classical
noncomputable section

variable {n : ℕ} {I R X : Type} [Fintype I] [Fintype X]

/-- The fibre of one rank. -/
def layer (rank : I → R) (r : R) : Finset I := {i | rank i = r}

/-- A zero quota omits the colour. A small rank has only one active colour. -/
structure Scheme (n : ℕ) (I R X : Type) [Fintype I] [Fintype X] where
  rank : I → R
  quota : R → X → ℕ
  pos : ∀ r, 0 < (layer rank r).card
  total : ∀ r, ∑ a, quota r a = (layer rank r).card
  low : ∀ r a, quota r a ≠ 0 → (layer rank r).card ≤ n * quota r a
  small : ∀ r, (layer rank r).card < 2 * n^100 →
    ∀ a, quota r a ≠ 0 → quota r a = (layer rank r).card

namespace Scheme
variable (S : Scheme n I R X)

def paint (i : I) : Law X where
  w a := (S.quota (S.rank i) a : ℝ) / (layer S.rank (S.rank i)).card
  nn a := by positivity
  total := by
    have h : 0 < ((layer S.rank (S.rank i)).card : ℝ) := Nat.cast_pos.mpr (S.pos _)
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, S.total, mul_inv_cancel₀ h.ne']

@[simp] theorem paint_w (i : I) (a : X) : (S.paint i).w a =
    (S.quota (S.rank i) a : ℝ) / (layer S.rank (S.rank i)).card := rfl

def Exact (x : I → X) : Prop :=
  ∀ r a, ((layer S.rank r).filter fun i => x i = a).card = S.quota r a

end Scheme
end
end Furedi.Rnd
