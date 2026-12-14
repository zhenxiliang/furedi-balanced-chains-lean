import FFlow
import DetProxy
import UDual

/-!
# From the local tests to normalized matching
The mass discrepancy is tested against arbitrary real functions. The auxiliary
potential in DetProxy lies on all vertices, including vertices outside the two
chosen parts. All error terms are finally paid for by edges inside the parts.
-/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi
set_option maxHeartbeats 1200000
variable {n r : ℕ} {p q : ℝ} {S : Finset (Cube n)}

theorem discrepancy (hn : U.Big n) (hr : Central n r)
    (hp : eta n ≤ p) (hq : eta n ≤ q) (ok : ∀ x, Safe r p q S x)
    (hz : ∑ x ∈ nodes n r, deg r x * error r (ampl r p q S) x = 0)
    (u : Cube n → ℝ) :
    ∑ x ∈ nodes n r, deg r x * error r (ampl r p q S) x * u x ≤
    (∑ e ∈ edges n r, mark S e.1 * mark S e.2 * |u e.1 - u e.2|) / (p*q) := by
  let b := ampl r p q S
  let v := Det.proxy r S u
  let H := ∑ e ∈ edges n r, mark S e.1 * mark S e.2 * |u e.1 - u e.2|
  have hnH : 0 ≤ H :=
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Det.mark_nn _ _) (Det.mark_nn _ _))
      (abs_nonneg _)
  have hb : ∀ x ∈ nodes n r, b x = mark S x / slot r p q x :=
    fun _ h => if_pos h
  have nb : ∀ x ∈ nodes n r, 0 ≤ b x := by
    intro x hx
    rw [hb _ hx]
    exact div_nonneg (Det.mark_nn _ _) (hn.e_pos.le.trans (by unfold slot; split <;> assumption))
  have hg : ∀ x ∈ nodes n r, Good r b x := fun x hx => (ok x).2 hx
  have bound : cost r b v ≤ 2^22/(p*q) * H := by
    refine le_trans (le_of_eq ?_) (Det.proxy_edges hn hr hp hq hb hg (fun x => (ok x).1) u)
    apply sum_congr rfl
    intro e he
    obtain ⟨hx,hy,_⟩ := in_edges.mp he
    unfold b
    rw [ampl_left hx,ampl_right hy]
  have h₁ := (le_abs_self _).trans (Det.proxy_correction hn hr hp hq hb hg u)
  have h₂ := ((le_abs_self _).trans (flow_bound hr.lt nb hg hz v)).trans
    (mul_le_mul_of_nonneg_left bound (mul_nonneg (by norm_num) tiny_pos.le))
  refine le_trans ?_ ((add_le_add h₁ h₂).trans ?_)
  · apply le_of_eq
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold v b
    ring
  have pq := mul_pos (hn.e_pos.trans_le hp) (hn.e_pos.trans_le hq)
  change 4*tiny/(p*q)*H + 8*tiny*(2^22/(p*q)*H) ≤ H/(p*q)
  calc
    _ = (4*tiny+8*tiny*2^22)*(H/(p*q)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (div_nonneg hnH pq.le) (by unfold tiny;norm_num)

theorem safe_shadow (hn : U.Big n) (hr : Central n r) {A B : Finset (Cube n)}
    (ha : A ⊆ lev n r) (hb : B ⊆ lev n (r+1)) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hp : eta n ≤ ratio A r) (hq : eta n ≤ ratio B (r+1))
    (ok : ∀ x, Safe r (ratio A r) (ratio B (r+1)) (A ∪ B) x) :
    Shadow A B :=
  U.shadow_of_variation hr.lt ha hb hna hnb
    (discrepancy hn hr hp hq ok (U.zero_error hr.lt ha hb hna hnb))

end Furedi
