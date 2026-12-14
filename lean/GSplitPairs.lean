import GSplitPack

/-!
# Exact prescribed partitions with rows of length at most two

Pair the two copies of each vertex obtained by adding a coordinate.
Length-two requests consume whole pairs, and the other pairs split into
singletons. Dimension zero is covered separately.
-/

open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
variable {n q : ℕ} {s : Fin q → ℕ}

namespace SplitCube

/-- Add a fresh coordinate and prescribe its value by a bit. -/
def lift (x : Cube n) (b : Fin 2) : Cube (n+1) :=
  if b = 0 then x.map (Fin.succEmb n) else insert 0 (x.map (Fin.succEmb n))

lemma zero_absent (x : Cube n) : 0 ∉ x.map (Fin.succEmb n) := by
  intro h
  obtain ⟨i, _, e⟩ := mem_map.mp h
  exact Fin.succ_ne_zero i e

lemma erase_lift (x : Cube n) (b : Fin 2) :
    (lift x b).erase 0 = x.map (Fin.succEmb n) := by
  unfold lift
  split
  · exact erase_eq_of_not_mem (zero_absent x)
  · exact erase_insert (zero_absent x)

lemma strict_bit (x : Cube n) : StrictMono (lift x) := by
  intro a b h
  have ha : a = 0 := by omega
  have hb : b ≠ 0 := by omega
  rw [lift, lift, if_pos ha, if_neg hb]
  exact ssubset_insert (zero_absent x)

lemma lift_inj {x y : Cube n} {a b : Fin 2} (h : lift x a = lift y b) :
    x = y ∧ a = b := by
  have e := congrArg (fun z : Cube (n+1) => z.erase 0) h
  dsimp only at e
  rw [erase_lift, erase_lift] at e
  obtain rfl := map_injective (Fin.succEmb n) e
  exact ⟨rfl, (strict_bit x).injective h⟩

end SplitCube

open SplitCube

/-- A perfect partition into pairs for every nonzero dimension. -/
theorem partitions_pairs (n : ℕ) : Partitions (n+1) (2^n) (fun _ => 2) := by
  let e : Fin (2^n) ≃ Cube n := Fintype.equivOfCardEq (by simp [Cube])
  let f : (Σ _ : Fin (2^n), Fin 2) → Cube (n+1) := fun z => lift (e z.1) z.2
  have inj : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨he, hb⟩ := lift_inj (x := e i) (y := e j) (a := a) (b := b) h
    obtain rfl := e.injective he
    obtain rfl := hb
    rfl
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨inj, by simp [Fintype.card_sigma, Cube, pow_succ]⟩
  exact ⟨Equiv.ofBijective f bij, fun i => strict_bit (e i)⟩

/-- Fill arbitrary singleton slots, allowing empty rows. -/
theorem partitions_le_one (hs : ∀ j, s j ≤ 1) (ht : ∑ j, s j = 2^n) :
    Partitions n q s := by
  refine ⟨Fintype.equivOfCardEq (by simp [Fintype.card_sigma, Cube, ht]), ?_⟩
  intro j x y h
  have := hs j
  omega

/-- A dimension-free result for every prescribed order of pairs and
singletons. The statement also allows empty rows. -/
theorem partitions_le_two (hs : ∀ j, s j ≤ 2) (ht : ∑ j, s j = 2^n) :
    Partitions n q s := by
  cases n with
  | zero =>
    apply partitions_le_one _ ht
    intro j
    simpa [ht] using (single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ j))
  | succ n =>
    apply (partitions_pairs n).split_divisible ht
    · intro j hj i
      rw [show s j = 2 from le_antisymm (hs j) hj]
    · intro j hj l hl
      rw [show s j = s l by have := hs l; omega]

theorem partitions_one_or_two (hs : ∀ j, s j = 1 ∨ s j = 2) (ht : ∑ j, s j = 2^n) :
    Partitions n q s :=
  partitions_le_two (fun j => by have := hs j; omega) ht

end Furedi
