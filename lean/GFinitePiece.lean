import GFiniteVerify

/-!
# Independent checks of pieces of a large table

A piece is summarized by its total mass and its two base expansions.
Summaries add under concatenation. Separate kernel checks bound the
working space while preserving the exact certificate statement.
-/
namespace Furedi.Transport.Packed

def localCheck (g : List ℕ) (lo hi : ℕ) (xs : List ℕ) (mass left right : ℕ) : Bool :=
  let n := g.sum
  let k := volume n / width n
  total xs == mass && tally src (n+2) xs == left && tally dst (n+2) xs == right &&
    xs.all (fun a => Block.allowed g k (entry lo) (entry hi) (src a) (dst a))

def Piece (g : List ℕ) (lo hi mass left right : ℕ) : Prop :=
  ∃ xs, localCheck g lo hi xs mass left right = true

variable {g : List ℕ} {lo hi m a b n c d : ℕ}

lemma checked (xs : List ℕ) (h : localCheck g lo hi xs m a b = true) :
    Piece g lo hi m a b := ⟨xs,h⟩

lemma total_append (x y : List ℕ) : total (x ++ y) = total x + total y := by
  induction x with
  | nil => simp [total]
  | cons a xs ih => simp [total,ih,Nat.add_assoc]

lemma tally_append (f : ℕ → ℕ) (bits : ℕ) (x y : List ℕ) :
    tally f bits (x ++ y) = tally f bits x + tally f bits y := by
  induction x with
  | nil => simp [tally]
  | cons a xs ih => simp [tally,ih,Nat.add_assoc]

lemma Piece.join (p : Piece g lo hi m a b) (q : Piece g lo hi n c d) :
    Piece g lo hi (m+n) (a+c) (b+d) := by
  obtain ⟨xs,hx⟩ := p
  obtain ⟨ys,hy⟩ := q
  refine ⟨xs++ys,?_⟩
  simp only [localCheck,Bool.and_eq_true,beq_iff_eq] at hx hy ⊢
  simp only [total_append,tally_append,List.all_append,hx,hy,Bool.and_true,and_self]

def arithmetic (n : List ℕ) (mass left right : ℕ) : Bool :=
  let b := 2^(n.sum+2)
  let goal := Block.inventory n b * b + width n.sum
  decide (volume n.sum + width n.sum < b) && decide (mass < b) &&
    left == goal && right == goal

theorem Piece.balanced (p : Piece g lo hi m a b) (h : arithmetic g m a b = true) :
    BalancedMin g.sum := by
  obtain ⟨xs,hx⟩ := p
  apply sound g lo hi xs
  simp only [localCheck,Bool.and_eq_true,beq_iff_eq] at hx
  simp only [check,hx,Bool.and_true]
  exact h

end Furedi.Transport.Packed
