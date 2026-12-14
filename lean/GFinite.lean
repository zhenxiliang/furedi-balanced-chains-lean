import FBase

/-!
# Doubling a partition along one coordinate

In odd dimension the width doubles on adding a coordinate. The same is
true of the remainder in division of the volume by the width, so two
copies of an equitable minimum partition give another such partition.
-/

open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi

def Nu (n : ℕ) (i : Fin (W n)) := 2^n / W n + if i.val < 2^n % W n then 1 else 0

def BalancedMin (n : ℕ) := Partitions n (W n) (Nu n)

variable {n m : ℕ} {s : Fin m → ℕ}

namespace Layers

def embed (b : Fin 2) (x : Cube n) : Cube (n+1) :=
  univ.filter (Fin.cases (motive := fun _ => Prop) (b = 1) fun i => i ∈ x)

@[simp] lemma zero_mem (b : Fin 2) (x : Cube n) : 0 ∈ embed b x ↔ b = 1 := by
  simp [embed]

@[simp] lemma succ_mem (b : Fin 2) (x : Cube n) (i : Fin n) :
    i.succ ∈ embed b x ↔ i ∈ x := by simp [embed]

lemma inj : Function.Injective (fun p : Cube n × Fin 2 => embed p.2 p.1) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ (h : embed b x = embed c y)
  apply Prod.ext
  · exact Finset.ext fun i => (succ_mem b x i).symm.trans (h ▸ succ_mem c y i)
  · have h' : b = 1 ↔ c = 1 := (zero_mem b x).symm.trans (h ▸ zero_mem c y)
    change b = c
    omega

lemma strict (b : Fin 2) : StrictMono (embed (n := n) b) := by
  intro x y h
  apply lt_of_le_of_ne
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [succ_mem,succ_mem]
      exact fun hi => h.le hi
  · exact fun e => h.ne (congrArg Prod.fst (inj (a₁ := (x,b)) (a₂ := (y,b)) e))

def equiv (n : ℕ) : Cube n × Fin 2 ≃ Cube (n+1) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp [Cube,Fintype.card_finset,pow_succ]⟩)

def rows (s : Fin m → ℕ) :
    (Σ i : Fin (m*2), Fin (s i.divNat)) ≃ (Σ i, Fin (s i)) × Fin 2 where
  toFun p := (⟨p.1.divNat,p.2⟩,p.1.modNat)
  invFun p := ⟨finProdFinEquiv (p.1.1,p.2),
    Fin.cast (by rw [← show ∀ i : Fin (m*2), (finProdFinEquiv.symm i).1 = i.divNat
      from fun _ => rfl,Equiv.symm_apply_apply]) p.1.2⟩
  left_inv := by
    rintro ⟨i,j⟩
    have e : finProdFinEquiv (i.divNat,i.modNat) = i := finProdFinEquiv.apply_symm_apply i
    exact Sigma.ext e ((Fin.heq_ext_iff (by dsimp only; rw [e])).mpr rfl)
  right_inv := by
    rintro ⟨⟨i,j⟩,b⟩
    have e := finProdFinEquiv.symm_apply_apply (i,b)
    rw [finProdFinEquiv_symm_apply] at e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext (Sigma.ext e₁ ((Fin.heq_ext_iff (by dsimp only; rw [e₁])).mpr rfl)) e₂

end Layers

theorem Partitions.double (h : Partitions n m s) :
    Partitions (n+1) (m*2) (fun i => s i.divNat) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨(Layers.rows s).trans ((f.prodCongr (Equiv.refl _)).trans (Layers.equiv n)),?_⟩
  intro i a b hab
  exact Layers.strict i.modNat (hf i.divNat hab)

lemma width_double (t : ℕ) : W (2*t+2) = W (2*t+1)*2 := by
  have hs := Nat.choose_symm (show t ≤ 2*t+1 by omega)
  rw [show 2*t+1-t = t+1 by omega] at hs
  unfold W
  rw [show (2*t+2)/2 = t+1 by omega,show (2*t+1)/2 = t by omega,
    Nat.choose_succ_succ,hs,mul_two]

def quota (v m : ℕ) (i : Fin m) := v/m + if i.val < v%m then 1 else 0

theorem Partitions.double_quota (h : Partitions n m (quota (2^n) m)) :
    Partitions (n+1) (m*2) (quota (2^(n+1)) (m*2)) := by
  have he : quota (2^(n+1)) (m*2) = (fun i => quota (2^n) m i.divNat) := by
    funext i
    simp only [quota,pow_succ,Nat.mul_div_mul_right _ _ (by decide : 0 < 2),
      Nat.mul_mod_mul_right,Fin.divNat,Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  rw [he]
  exact h.double

theorem BalancedMin.even {t : ℕ} (h : BalancedMin (2*t+1)) : BalancedMin (2*t+2) := by
  change Partitions _ _ (quota (2^(2*t+2)) (W (2*t+2)))
  rw [width_double]
  exact Partitions.double_quota h

end Furedi
