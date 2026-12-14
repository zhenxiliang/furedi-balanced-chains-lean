import DetMask
import FBase

/-!
# Local detour tests on consecutive ranks
A route has a common core and seven distinct coordinates outside the core.
Fixing a pair of proxies, or fixing a carrier edge, gives two different
fibres of the same finite set of routes.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical
noncomputable section

abbrev Edge (n : ℕ) := Cube n × Cube n
abbrev Quad (n : ℕ) := Edge n × Edge n
abbrev Path (n : ℕ) := Cube n × (Letter ↪ Fin n)

variable {n : ℕ}

def paths (n r : ℕ) : Finset (Path n) :=
  univ.filter fun d => d.1.card + 3 = r ∧ ∀ i, d.2 i ∉ d.1

def loc (d : Path n) (t : Slot) : Cube n := d.1 ∪ (mask t).map d.2
def ends (d : Path n) : Quad n := ((loc d 13, loc d 12), (loc d 0, loc d 11))
def via (j : Step) (d : Path n) : Edge n := (loc d (lo j), loc d (hi j))
def query (T : Finset Slot) (d : Path n) : Finset (Cube n) := T.image (loc d)
def ok (T : Finset Slot) (S : Finset (Cube n)) (d : Path n) : Prop :=
  ∀ v ∈ query T d, v ∈ S

def GoodQuad (r : ℕ) (z : Quad n) : Prop :=
  z.1 ∈ edges n r ∧ z.2.1 ∈ upper r z.1.1 ∧ z.2.2 ∈ lower r z.1.2 ∧
    z.2.1 ≠ z.1.2 ∧ z.2.2 ≠ z.1.1

def quadsAt (r : ℕ) (x : Cube n) : Finset (Quad n) :=
  univ.filter fun z => GoodQuad r z ∧ z.1.1 = x

def carriersAt (r : ℕ) (x : Cube n) : Finset (Edge n) :=
  (edges n r).filter fun w => w.1 = x

def bottomSet (r : ℕ) (z : Quad n) := (paths n r).filter fun d => ends d = z
def topSet (r : ℕ) (w : Edge n) (j : Step) := (paths n r).filter fun d => via j d = w

def counted (F : Finset (Path n)) (T : Finset Slot) (S : Finset (Cube n)) : ℝ :=
  (F.filter (ok T S)).card

def weight (p q : ℝ) := p^5 * q^5
def bonus (p q : ℝ) (b : Fin 3) := if b = 1 then p else if b = 2 then q else 1

def Bottom (r : ℕ) (p q : ℝ) (S : Finset (Cube n)) (z : Quad n) : Prop :=
  GoodQuad r z → (n:ℝ)^4 * weight p q / 2^9 ≤ counted (bottomSet r z) inner S

def Top (r : ℕ) (p q : ℝ) (S : Finset (Cube n)) (w : Edge n) (j : Step) (b : Fin 3) : Prop :=
  counted (topSet r w j) (other j b) S ≤ 2 * (n:ℝ)^6 * (weight p q * bonus p q b)

def GoodAt (r : ℕ) (p q : ℝ) (S : Finset (Cube n)) (x : Cube n) : Prop :=
  (∀ z ∈ quadsAt r x, Bottom r p q S z) ∧
  (∀ w ∈ carriersAt r x, ∀ j b, Top r p q S w j b)

end
end Furedi.Det
