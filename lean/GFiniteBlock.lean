import GFiniteHall
import GFinitePath

/-!
# Coordinate blocks and their orbits

A colour is a mixed-radix encoding of the counts in the coordinate
blocks. The radices are one larger than the block sizes. Positive
transportation between two colours requires only digitwise comparison.
-/
open Finset BooleanExtensions
open scoped Classical
namespace Furedi.Transport
namespace Block

def cmp : List ℕ → ℕ → ℕ → Bool
  | [], i, j => i == 0 && j == 0
  | n :: ns, i, j => decide (i % (n+1) ≤ j % (n+1)) && cmp ns (i / (n+1)) (j / (n+1))

def inventory : List ℕ → ℕ → ℕ
  | [], _ => 1
  | n :: ns, b => (b+1)^n * inventory ns (b^(n+1))

noncomputable section
variable {m n : ℕ} {ns : List ℕ}

def rename {α β : Type} (e : α ≃ β) : Finset α ≃o Finset β :=
  ⟨e.finsetCongr, fun {_ _} => map_subset_map⟩

def split (n m : ℕ) : Cube (n+m) ≃o Cube n × Cube m :=
  (rename finSumFinEquiv.symm).trans Finset.sumEquiv

def act {α β : Type} [PartialOrder α] [PartialOrder β] (e : α ≃o α) (f : β ≃o β) :
    α × β ≃o α × β :=
  ⟨e.toEquiv.prodCongr f.toEquiv, fun {_ _} =>
    Prod.le_def.trans ((and_congr e.le_iff_le f.le_iff_le).trans Prod.le_def.symm)⟩

def color : (g : List ℕ) → Cube g.sum → ℕ
  | [], _ => 0
  | n :: ns, x =>
    (split n ns.sum x).1.card + (n+1) * color ns (split n ns.sum x).2

lemma head (x : Cube (n::ns).sum) : color (n::ns) x % (n+1) = (split n ns.sum x).1.card := by
  rw [color,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  exact Nat.lt_succ.mpr (by simpa using card_le_univ (split n ns.sum x).1)

lemma tail (x : Cube (n::ns).sum) :
    color (n::ns) x / (n+1) = color ns (split n ns.sum x).2 := by
  rw [color,Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt,zero_add]
  exact Nat.lt_succ.mpr (by simpa using card_le_univ (split n ns.sum x).1)

lemma rank_orbit (x y : Cube n) (h : x.card = y.card) :
    ∃ e : Cube n ≃o Cube n, e x = y ∧ ∀ z, (e z).card = z.card := by
  let p (i : Fin n) := i ∈ x
  let q (i : Fin n) := i ∈ y
  have ha : Fintype.card {i // p i} = Fintype.card {i // q i} := by
    simp [p,q,h]
  have hb : Fintype.card {i // ¬p i} = Fintype.card {i // ¬q i} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,ha]
  let a := Fintype.equivOfCardEq ha
  let b := Fintype.equivOfCardEq hb
  let e := (Equiv.sumCompl p).symm.trans ((a.sumCongr b).trans (Equiv.sumCompl q))
  refine ⟨rename e,?_,fun _ => card_map _⟩
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  change e.toEmbedding i ∈ x.map e.toEmbedding ↔ q (e i)
  rw [mem_map']
  obtain ⟨u,rfl⟩ := (Equiv.sumCompl p).surjective i
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply]
  cases u with
  | inl u => exact iff_of_true u.property (a u).property
  | inr u => exact iff_of_false u.property (b u).property

lemma orbit (g : List ℕ) (x y : Cube g.sum) (h : color g x = color g y) :
    ∃ e : Cube g.sum ≃o Cube g.sum, e x = y ∧ ∀ z, color g (e z) = color g z := by
  induction g with
  | nil =>
    refine ⟨OrderIso.refl _,?_,fun _ => rfl⟩
    ext i
    exact Fin.elim0 i
  | cons n ns ih =>
    let u := split n ns.sum
    obtain ⟨e,he,hc⟩ := rank_orbit (u x).1 (u y).1 (by
      unfold u
      rw [← head,← head,h])
    obtain ⟨f,hf,hd⟩ := ih (u x).2 (u y).2 (by
      unfold u
      rw [← tail,← tail,h])
    refine ⟨u.trans ((act e f).trans u.symm),?_,?_⟩
    · apply u.injective
      exact (u.apply_symm_apply ((act e f) (u x))).trans (Prod.ext he hf)
    · intro z
      rw [color,color]
      let v (w : Cube n × Cube ns.sum) := w.1.card + (n+1) * color ns w.2
      exact (congrArg v (u.apply_symm_apply ((act e f) (u z)))).trans
        (congrArg₂ (· + ·) (hc (u z).1) (congrArg ((n+1) * ·) (hd (u z).2)))

lemma realize {g : List ℕ} {i j : ℕ} (h : cmp g i j = true) :
    ∃ x y, color g x = i ∧ color g y = j ∧ x ≤ y := by
  induction g generalizing i j with
  | nil =>
    simp only [cmp,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨∅,∅,h.1.symm,h.2.symm,le_rfl⟩
  | cons n ns ih =>
    simp only [cmp,Bool.and_eq_true,decide_eq_true_eq] at h
    have hj : j % (n+1) ≤ (univ : Cube n).card := by
      simpa using Nat.le_of_lt_succ (Nat.mod_lt j (Nat.succ_pos n))
    obtain ⟨y,_,hy⟩ := exists_subset_card_eq hj
    obtain ⟨x,hxy,hx⟩ := exists_subset_card_eq (h.1.trans_eq hy.symm)
    obtain ⟨a,b,ha,hb,hab⟩ := ih h.2
    refine ⟨(split n ns.sum).symm (x,a),(split n ns.sum).symm (y,b),?_,?_,
      (split n ns.sum).symm.monotone (Prod.mk_le_mk.mpr ⟨hxy,hab⟩)⟩
    · rw [color,OrderIso.apply_symm_apply]
      simp only [hx,ha,Nat.mod_add_div]
    · rw [color,OrderIso.apply_symm_apply]
      simp only [hy,hb,Nat.mod_add_div]

lemma inventory_eq (g : List ℕ) (b : ℕ) :
    ∑ x, b ^ color g x = inventory g b := by
  induction g generalizing b with
  | nil => simp [color,inventory,Cube,Fintype.card_finset]
  | cons n ns ih =>
    let u := split n ns.sum
    have hw : ∑ x : Cube n, b ^ x.card = (b+1)^n := by
      simpa using sum_pow_mul_eq_add_pow b 1 (univ : Cube n)
    rw [inventory,← hw,← ih]
    calc
      _ = ∑ z : Cube n × Cube ns.sum, b ^ z.1.card * (b^(n+1)) ^ color ns z.2 := by
        apply Fintype.sum_equiv u.toEquiv
        intro x
        rw [color,pow_add,pow_mul]
        rfl
      _ = _ := by rw [Fintype.sum_prod_type,sum_mul]; simp only [mul_sum]

end
end Block
end Furedi.Transport
