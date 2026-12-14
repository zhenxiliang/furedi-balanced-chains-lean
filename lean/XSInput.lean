import XAInput
import FTSound

/-!
# Finite local templates with empty requests at the rod tops

The input is an integer stock. Its output contains a full set of tickets
and a realization for every transitive relation respecting the rods.
The proof of the probability bound can be supplied independently.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer
open FiniteTable Rewire

variable {n m q h u t k d K : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

inductive ValidSmall (n m q : ℕ) : Prop where
  | of_tickets {h : ℕ} {R A ι : Type} [Fintype R] [Fintype A] [Fintype ι]
      {b : R → ℕ} {τ : A → ℕ} {top : R ↪ A} {rep : A → Site b q}
      {P : Inner.Pairs ι A} {long : Bool}
      (D : ShortTickets n m h b τ top rep)
      (f : ∀ le : Site b q → Site b q → Prop,
        (∀ {x y z}, le x y → le y z → le x z) →
        (∀ x y, Site.follows x y → le x y) →
        AbstractFlexible le τ rep P long) : ValidSmall n m q

namespace Short

structure Header (n m q h K d : ℕ) (long style : Bool) : Prop where
  dim : 53 ≤ n
  odd : n = 2*m+1
  cut : q+h=m
  types : 3 ≤ h
  short : 2 ≤ K
  room : K+2 ≤ q
  space : n.choose (q+1) ≤ 2*n.choose q
  empty : 0 < d → long = false ∧ style = false

def check (n m q h K d : ℕ) (long style : Bool) (s : Stock) : Bool :=
  let B := codeBase n
  53 ≤ n && n == 2*m+1 && q+h == m && 3 ≤ h && 2 ≤ K && K+2 ≤ q &&
    chooseFast n (q+1) ≤ 2*chooseFast n q && (d == 0 || (!long && !style)) &&
    testStock h K long style s &&
    st s (fun _ => 1) < B && st s (pcode 1) + fillerCode 1 n q K long + d < B &&
    st s (fun p => B^(p.extent long)) == B * poly B (fun i => source n q K long (i+1)) K &&
    st s (pcode B) + fillerCode B n q K long + d == poly B (target n q) h

structure Plan (n m q h K d : ℕ) (long style : Bool) (s : Stock) : Prop where
  head : Header n m q h K d long style
  stock : testStock h K long style s
  cols : ∀ k, 1 ≤ k → k ≤ K → copiesAt s long k = source n q K long k
  items : ∀ t<h, tally n q K d long s t = demand n q t

variable {s : Stock}

lemma recover (hc : check n m q h K d long style s) : Plan n m q h K d long style s := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩ := hc
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,chooseFast_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨a₁,a₂⟩,a₃⟩,a₄⟩,a₅⟩,a₆⟩,a₇⟩,a₈⟩ := a
  have hn : 0 < n := by omega
  exact ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,fun u => by simpa using a₈.resolve_left u.ne'⟩,
    b,extract_cols hn b c f,extract_items hn a₄ b e g⟩

lemma Header.mid (H : Header n m q h K d long style) : q ≤ n/2 := by
  have := H.odd
  have := H.cut
  omega

/-- Restore all full rods, including their previously shortened tails. -/
lemma Plan.rows (H : Plan n m q h K d long style s) :
    ∃ p : Rod n q → Pattern, (∀ i, (p i).valid h long style) ∧
      (∀ i, (p i).extent long = q+1-birth n q i) ∧
      ∀ t<h, (∑ i, (p i).hits t) + (if t=0 then d else 0) = demand n q t := by
  have z := H.head
  have f (i : Rod n q) : 1 ≤ retained K long i ∧ retained K long i ≤ K := by
    have a := retained_range z.short long i
    exact ⟨a.1,a.2.1⟩
  obtain ⟨p,hp,hl,hc⟩ := fit_stock H.stock _ f (fun k a b =>
    (retained_count z.mid z.room long a b).trans (H.cols k a b).symm)
  refine ⟨fun i => (p i).extend long (loose K long i),
    fun i => Pattern.extend_valid (hp i) z.types _,?_,?_⟩
  · intro i
    rw [Pattern.extend_len _ _ _ z.short z.room,hl]
    exact Nat.add_sub_of_le (retained_range z.short long i).2.2
  intro t ht
  rw [Pattern.extend_total _ _ _ z.mid z.short z.room,hc]
  exact H.items t ht

end Short

end Furedi.Outer
