import FTRods

/-! Realize the specified multiplicities and assign each pattern to a
rod with a prefix of exactly the correct length. -/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Outer.FiniteTable

variable {n m q h u r t : ℕ} {R J : Type} {b : R → ℕ} {long style : Bool}
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {K k d : ℕ} {s : Stock}

abbrev Copy (s : Stock) := Σ i : Fin s.length, Fin (s.get i).1
def pattern (s : Stock) (i : Copy s) : Pattern := (s.get i.1).2

lemma sum_copy (s : Stock) (f : Pattern → ℕ) :
    ∑ i : Copy s, f (pattern s i) = st s f := by
  rw [Fintype.sum_sigma]
  simp only [pattern,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun x : ℕ × Pattern => x.1 * f x.2) ∘ s.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get,st]

lemma align_keys {I J : Type} [Fintype I] [Fintype J] (f : I → ℕ) (g : J → ℕ)
    (hf : ∀ i, 1 ≤ f i ∧ f i ≤ K) (hg : ∀ j, 1 ≤ g j ∧ g j ≤ K)
    (cnt : ∀ k, 1 ≤ k → k ≤ K →
      (∑ i, if f i = k then 1 else 0) = ∑ j, if g j = k then 1 else 0) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  have card (k : ℕ) : Fintype.card {i // f i = k} = Fintype.card {j // g j = k} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,card_filter,card_filter]
    by_cases hk : 1 ≤ k ∧ k ≤ K
    · exact cnt k hk.1 hk.2
    have a (i) : f i ≠ k := by have := hf i;omega
    have b (j) : g j ≠ k := by have := hg j;omega
    simp [a,b]
  let e (k) := Fintype.equivOfCardEq (card k)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

lemma fit_stock {I : Type} [Fintype I] (hs : testStock h K long style s) (f : I → ℕ)
    (hf : ∀ i, 1 ≤ f i ∧ f i ≤ K)
    (hc : ∀ k, 1 ≤ k → k ≤ K →
      (∑ i, if f i = k then 1 else 0) = copiesAt s long k) :
    ∃ p : I → Pattern, (∀ i, (p i).valid h long style) ∧
      (∀ i, (p i).extent long = f i) ∧
      ∀ t, (∑ i, (p i).hits t) = st s (Pattern.hits t) := by
  let g (i : Copy s) := (pattern s i).extent long
  have val (i : Copy s) := ok_stock hs _ (s.get_mem i.1)
  have c (k) (a : 1 ≤ k) (b : k ≤ K) :
      (∑ i, if f i = k then 1 else 0) = ∑ j, if g j = k then 1 else 0 := by
    rw [hc k a b,copiesAt,← sum_copy]
    apply sum_congr rfl
    intro j _
    simp only [g,eq_comm]
  obtain ⟨e,he⟩ := align_keys f g hf (fun i => (val i).2) c
  refine ⟨fun i => pattern s (e i),fun i => (val _).1,he,?_⟩
  intro t
  exact (e.sum_comp (fun j => (pattern s j).hits t)).trans (sum_copy s _)

lemma Plan.assign (D : Plan n m q h K d long style s) :
    ∃ p : Rod n q → Pattern, (∀ i, (p i).valid h long style) ∧
      (∀ i, (p i).extent long = retained K long i) ∧
      ∀ t, (∑ i, (p i).hits t) = st s (Pattern.hits t) := by
  refine fit_stock D.stock _ (fun i => ?_) ?_
  · have a := retained_range D.head.short long i
    exact ⟨a.1,a.2.1⟩
  exact fun k a b =>
    (retained_count D.head.mid D.head.room long a b).trans (D.cols k a b).symm

end Furedi.Outer.FiniteTable
