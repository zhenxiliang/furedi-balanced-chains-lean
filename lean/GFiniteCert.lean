import GFinite

/-!
# Checking explicit partitions

Mask bit i records coordinate i. OR of the singleton bits at all labels
certifies coverage. Since the row lengths already account for exactly
the volume, coverage implies injectivity as well.
-/
open BooleanExtensions Finset
namespace Furedi

def mask (n x : ℕ) : Cube n := univ.filter fun i => x.testBit i.val

@[simp] lemma mem_mask {n x : ℕ} {i : Fin n} :
    i ∈ mask n x ↔ x.testBit i.val = true := by simp [mask]

lemma mask_mono {x y : ℕ} (h : x &&& y = x) (n : ℕ) : mask n x ≤ mask n y := by
  intro i hi
  have hx := mem_mask.mp hi
  have he := congrArg (fun a : ℕ => a.testBit i.val) h
  simp only [Nat.testBit_and,hx,Bool.true_and] at he
  exact mem_mask.mpr he

noncomputable def maskEquiv (n : ℕ) : Fin (2^n) ≃ Cube n :=
  Equiv.ofBijective (fun i => mask n i.val) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Cube,Fintype.card_finset]⟩
    intro x y (e : mask n x.val = mask n y.val)
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    rw [← Nat.mod_eq_of_lt x.isLt,← Nat.mod_eq_of_lt y.isLt,
      Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · simp only [hi,decide_true,Bool.true_and]
      exact Bool.eq_iff_iff.mpr ((mem_mask (n:=n) (i:=⟨i,hi⟩)).symm.trans (e ▸ mem_mask))
    · simp [hi]

lemma quota_card_initial {r w : ℕ} (h : r ≤ w) :
    Fintype.card {i : Fin w // i.val < r} = r := by
  let e : {i : Fin w // i.val < r} ≃ Fin r :=
    ⟨fun i => ⟨i.val.val,i.property⟩, fun j => ⟨j.castLE h,j.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_fin]

lemma quota_sum (v m : ℕ) (hm : 0 < m) : ∑ i, quota v m i = v := by
  have h := quota_card_initial (Nat.mod_lt v hm).le
  rw [Fintype.card_subtype,card_filter] at h
  simp only [quota,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,h]
  exact (Nat.div_add_mod v m)

namespace Explicit

def bits : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| bits xs

lemma covers {x : ℕ} {xs : List ℕ} (h : (bits xs).testBit x = true) : x ∈ xs := by
  induction xs with
  | nil => simp [bits] at h
  | cons a xs ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp Eq.symm ih)

def ordered : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x &&& y == x) && ordered xs

lemma subset {xs : List ℕ} (h : ordered xs = true) (i j : Fin xs.length) (hij : i < j) :
    xs.get i &&& xs.get j = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    simp only [ordered,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
    rcases i with ⟨_|i,hi⟩ <;> rcases j with ⟨_|j,hj⟩
    · exact False.elim (by omega)
    · exact h.1 _ (List.get_mem xs ⟨j,by simpa using hj⟩)
    · exact False.elim (Nat.not_lt_zero (i+1) hij)
    · exact ih h.2 ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ (Nat.lt_of_succ_lt_succ hij)

def valid (q : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | r, x :: xs => (x.length == (q + if 0 < r then 1 else 0)) &&
      ordered x && valid q (r-1) xs

lemma at_row {xs : List (List ℕ)} {q r : ℕ} (h : valid q r xs = true)
    (i : Fin xs.length) :
    (xs.get i).length = q + (if i.val < r then 1 else 0) ∧ ordered (xs.get i) = true := by
  induction xs generalizing r with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
    rcases i with ⟨_|i,hi⟩
    · exact h.1
    · have hh := ih h.2 ⟨i,by simpa using hi⟩
      simpa only [List.get_cons_succ,show i+1 < r ↔ i < r-1 by omega] using hh

def check (n m : ℕ) (rows : List (List ℕ)) : Bool :=
  rows.length == m && valid (2^n/m) (2^n%m) rows && bits rows.flatten == 2^(2^n)-1

theorem sound {n m : ℕ} (rows : List (List ℕ)) (hm : 0 < m) (hc : check n m rows = true) :
    Partitions n m (quota (2^n) m) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨rfl,hv⟩,hb⟩ := hc
  let S (i : Fin rows.length) := (rows.get i).length
  have hs : S = quota (2^n) rows.length := funext fun i => (at_row hv i).1
  let f (p : Σ i, Fin (S i)) := mask n ((rows.get p.1).get p.2)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · intro z
      obtain ⟨x,rfl⟩ := (maskEquiv n).surjective z
      have hx : x.val ∈ rows.flatten := covers (by rw [hb,Nat.testBit_two_pow_sub_one]; simp [x.isLt])
      obtain ⟨row,hr,hx⟩ := List.mem_flatten.mp hx
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hx
      exact ⟨⟨i,j⟩,congrArg (mask n) hj⟩
    · simp only [Cube,Fintype.card_sigma,Fintype.card_finset,Fintype.card_fin,hs,quota_sum _ _ hm]
  rw [← hs]
  refine ⟨Equiv.ofBijective f hf,?_⟩
  intro i a b hab
  apply lt_of_le_of_ne
  · exact mask_mono (subset (at_row hv i).2 a b hab) n
  · intro he
    have e : (⟨i,a⟩ : Σ i, Fin (S i)) = ⟨i,b⟩ := hf.injective he
    exact hab.ne (by cases e; rfl)

theorem balanced {n : ℕ} (rows : List (List ℕ)) (h : check n (W n) rows = true) :
    BalancedMin n := sound rows (Nat.choose_pos (Nat.div_le_self n 2)) h

end Explicit
end Furedi
