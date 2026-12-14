import RndDefs

/-! Divide the quota of each colour as evenly as possible among the groups
of its rank. This keeps the rank totals exact, with no transportation theorem. -/
namespace Furedi.Rnd
open Finset TestRounding
open scoped Classical
noncomputable section
variable {I R X : Type} [Fintype I] [Fintype X] {n : ℕ}

@[simp] theorem mem_layer (rank : I → R) (r : R) (i : I) :
    i ∈ layer rank r ↔ rank i = r := by simp [layer]

/-- Assign exactly the given multiplicities to the subgroups of each fibre. -/
theorem assign (rank : I → R) (Y : R → Type) [∀ r, Fintype (Y r)]
    (q : ∀ r, Y r → ℕ) (total : ∀ r, ∑ a, q r a = (layer rank r).card) :
    ∃ f : I → Sigma Y, (∀ i, (f i).1 = rank i) ∧
      ∀ r a, (layer f ⟨r,a⟩).card = q r a := by
  let e (r : R) : (layer rank r) ≃ (Σ a, Fin (q r a)) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_fin,total])
  let f := fun i : I => Sigma.mk (rank i) (e (rank i) ⟨i,by simp⟩).1
  refine ⟨f,fun _ => rfl,?_⟩
  intro r a
  have ef (u : layer rank r) : f u.1 = ⟨r,(e r u).1⟩ := by
    obtain ⟨i,hi⟩ := u
    have h := (mem_layer _ _ _).mp hi
    subst r
    rfl
  have eq : layer f ⟨r,a⟩ = (layer rank r).filter (fun i => f i = ⟨r,a⟩) := by
    ext i
    simp only [mem_layer,mem_filter]
    exact ⟨fun h => ⟨congrArg Sigma.fst h,h⟩,fun h => h.2⟩
  rw [eq,card_filter,←sum_attach]
  let test := fun x : (Σ b, Fin (q r b)) => if x.1 = a then (1:ℕ) else 0
  have ec : (∑ u : layer rank r, if f u.1 = ⟨r,a⟩ then (1:ℕ) else 0) = ∑ x, test x := by
    refine Fintype.sum_equiv (e r) _ test ?_
    intro u
    simp [test,ef]
  refine ec.trans ?_
  rw [Fintype.sum_sigma]
  rw [sum_eq_single a]
  · simp [test]
  · intro b _ hb
    simp [test,hb]
  · simp

/-- Local quotas in one group. -/
def consistent (s : Finset I) (q : X → ℕ) (x : I → X) : Prop :=
  ∀ a, (s.filter fun i => x i = a).card = q a

theorem assign_uniform (rank : I → R) (q : R → X → ℕ)
    (total : ∀ r, ∑ a, q r a = (layer rank r).card) :
    ∃ f : I → X, ∀ r, consistent (layer rank r) (q r) f := by
  obtain ⟨f,hr,hf⟩ := assign rank (fun _ => X) q total
  refine ⟨fun i => (f i).2,?_⟩
  intro r a
  rw [←hf]
  congr 1
  ext i
  simp only [mem_filter,mem_layer]
  rw [←hr]
  cases f i
  simp

/-- Number of groups in a layer of size N. -/
def bins (n N : ℕ) := max 1 (N/(2*n^100))

theorem bins_pos (n N : ℕ) : 0 < bins n N := le_max_left 1 _

def share (q d i : ℕ) := q/d + if i < q%d then 1 else 0

@[simp] theorem share_zero (d i : ℕ) : share 0 d i = 0 := by simp [share]
@[simp] theorem share_one (q i : ℕ) : share q 1 i = q := by simp [share,Nat.mod_one]

theorem share_sum (q d : ℕ) (hd : 0 < d) : ∑ i : Fin d, share q d i.val = q := by
  have h : (range d).filter (fun i => i < q%d) = range (q%d) := by
    ext i
    simp only [mem_filter,mem_range]
    exact ⟨fun u => u.2,fun u => ⟨u.trans (Nat.mod_lt q hd),u⟩⟩
  rw [Fin.sum_univ_eq_sum_range (share q d) d]
  simp only [share,sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_boole,h,Nat.cast_id]
  exact Nat.div_add_mod _ _

theorem share_bounds (q d i : ℕ) (hd : 0 < d) :
    d * share q d i ≤ q + d ∧ q ≤ d * share q d i + d := by
  have h := Nat.div_add_mod q d
  have hm := Nat.mod_lt q hd
  unfold share
  split <;> simp only [Nat.mul_add,mul_one,mul_zero] <;> omega

namespace Scheme
variable (S : Scheme n I R X)

def num (r : R) := bins n (layer S.rank r).card

abbrev Group := Σ r, Fin (S.num r)

def amount (g : S.Group) (a : X) : ℕ := share (S.quota g.1 a) (S.num g.1) g.2.val

def size (g : S.Group) : ℕ := ∑ a, S.amount g a

theorem amount_sum (r : R) (a : X) : ∑ i : Fin (S.num r), S.amount ⟨r,i⟩ a = S.quota r a :=
  share_sum (S.quota r a) _ (bins_pos _ _)

theorem size_sum (r : R) : ∑ i : Fin (S.num r), S.size ⟨r,i⟩ = (layer S.rank r).card := by
  unfold size
  rw [sum_comm]
  simp only [S.amount_sum,S.total]

/-- Grouping of the underlying vertices. -/
structure Split where
  key : I → S.Group
  rank : ∀ i, (key i).1 = S.rank i
  count : ∀ g, (layer key g).card = S.size g

theorem split_exists : Nonempty S.Split := by
  obtain ⟨f,hr,hf⟩ := assign S.rank (fun r => Fin (S.num r))
    (fun r i => S.size ⟨r,i⟩) S.size_sum
  exact ⟨⟨f,hr,fun g => hf g.1 g.2⟩⟩

namespace Split
variable {S} (P : S.Split)

theorem witness : ∃ x : I → X, ∀ g, consistent (layer P.key g) (S.amount g) x :=
  assign_uniform P.key S.amount fun g => (P.count g).symm

theorem exact_of_consistent (x : I → X)
    (h : ∀ g, consistent (layer P.key g) (S.amount g) x) : S.Exact x := by
  intro r a
  rw [←S.amount_sum]
  simp only [←h _ a,card_filter]
  have he (i : I) : ∑ j : Fin (S.num r),
      (if P.key i = ⟨r,j⟩ then (if x i = a then (1:ℕ) else 0) else 0) =
      if S.rank i = r then (if x i = a then (1:ℕ) else 0) else 0 := by
    rw [←P.rank i]
    cases P.key i with
    | mk t b =>
      by_cases eq : t = r
      · subst t
        simp
      · simp [eq]
  unfold layer
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←he]
  apply sum_congr rfl
  intro j _
  split <;> simp_all

end Split
end Scheme
end
end Furedi.Rnd
