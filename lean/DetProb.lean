import DetMean
import RndMoment
import FSpace

/-!
# Simultaneous local detour tests
With the independent paint law, each prescribed test fails with
probability at most n^(-200). The final union is taken at a fixed root.
-/
namespace Furedi.Det
open BooleanExtensions Finset TestRounding
open scoped Classical
noncomputable section

variable {n r : ℕ} {p q : ℝ} {X : Type} [Fintype X]
variable {F : Finset (Path n)} {L : Finset Letter} {a : Slot} {T : Finset Slot} {x : Cube n}

omit [Fintype X] in
private theorem counted_classical (F : Finset (Path n)) (T : Finset Slot)
    (A : Cube n → X → Prop) (c : Cube n → X) :
    counted F T (univ.filter fun v => A v (c v)) =
      (letI : DecidableEq (Cube n) := fun i j => Classical.propDecidable (i = j)
       ((F.filter fun d => ∀ v ∈ query T d, A v (c v)).card:ℝ)) := by
  rw [counted_filter]
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply congrArg card
  ext d
  simp only [mem_filter]

private theorem concentration (hn : 2^320 ≤ n) (hp : eta n ≤ p) (hq : eta n ≤ q)
    (μ : Cube n → Law X) (A : Cube n → X → Prop)
    (hp' : ∀ v ∈ lev n r, (μ v).prob (A v) = p)
    (hq' : ∀ v ∈ lev n (r+1), (μ v).prob (A v) = q)
    (h : Fiber r F L a x T) :
    (joint μ).prob (fun c => ((n:ℝ)^L.card * target T p q)/2^9 <
      |counted F T (univ.filter fun v => A v (c v)) - F.card * target T p q|) ≤
        1/(n:ℝ)^200 := by
  let ρ := fun v => (μ v).prob (A v)
  have hp0 := (U.Big.e_pos hn).trans_le hp
  have hq0 := (U.Big.e_pos hn).trans_le hq
  have hw : 0 < target T p q := by unfold target; positivity
  have hsize : ∀ d ∈ F, (query T d).card ≤ 11 := fun d hd => by
    rw [query_card (h.valid hd)]
    exact h.queries
  have hm : ∀ d ∈ F, ∏ v ∈ query T d, ρ v = target T p q := fun d hd =>
    query_rate (ρ := ρ) hp' hq' (h.valid hd) T
  have hl : ∀ d ∈ F, ∀ v ∈ query T d, eta n ≤ ρ v := fun d hd =>
    query_lower (ρ := ρ) hp' hq' hp hq (h.valid hd) T
  simp only [counted_classical]
  apply Rnd.high_moment hn μ A F (query T) hw hsize hm h.card_le
  intro S hs
  have e : (fun (i j : Cube n) => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Cube n)) := Subsingleton.elim _ _
  rw [e]
  exact h.overlap hn hw.le hl hm S hs

theorem bottom_prob (hn : 2^320 ≤ n) (hr : n ≤ 3*(r+1)) (hr' : 3*r ≤ 2*n)
    (hp : eta n ≤ p) (hq : eta n ≤ q) (μ : Cube n → Law X) (A : Cube n → X → Prop)
    (hp' : ∀ v ∈ lev n r, (μ v).prob (A v) = p)
    (hq' : ∀ v ∈ lev n (r+1), (μ v).prob (A v) = q)
    (z : Quad n) :
    (joint μ).prob (fun c => ¬ Bottom r p q (univ.filter fun v => A v (c v)) z) ≤
      1/(n:ℝ)^200 := by
  have h := concentration hn hp hq μ A hp' hq' (bottom_fiber r z)
  rw [spare_card,target_inner] at h
  apply le_trans _ h
  apply Law.prob_le
  intro c hc
  by_cases hg : GoodQuad r z
  · have hc' := not_le.mp (fun hu => hc (fun _ => hu))
    have hl := bottom_card_lower ((by norm_num : 48 ≤ 10^60).trans (U.Big.nat hn)) hr hr' hg
    have hp0 := (U.Big.e_pos hn).trans_le hp
    have hq0 := (U.Big.e_pos hn).trans_le hq
    have hw : 0 ≤ weight p q := by unfold weight; positivity
    apply lt_abs.mpr
    right
    linarith only [hc',mul_le_mul_of_nonneg_right hl hw]
  · exact (hc (fun h => (hg h).elim)).elim

theorem top_prob (hn : 2^320 ≤ n) (hp : eta n ≤ p) (hq : eta n ≤ q)
    (μ : Cube n → Law X) (A : Cube n → X → Prop)
    (hp' : ∀ v ∈ lev n r, (μ v).prob (A v) = p)
    (hq' : ∀ v ∈ lev n (r+1), (μ v).prob (A v) = q)
    (w : Edge n) (j : Step) (b : Fin 3) :
    (joint μ).prob (fun c => ¬ Top r p q (univ.filter fun v => A v (c v)) w j b) ≤
      1/(n:ℝ)^200 := by
  have h := concentration hn hp hq μ A hp' hq' (top_fiber r w j b)
  have hs := (top_fiber r w j b).card_le
  rw [free_card,target_other] at h
  rw [free_card] at hs
  apply le_trans _ h
  apply Law.prob_le
  intro c hc
  have hn' : ((topSet r w j).card:ℝ) ≤ (n:ℝ)^6 := by exact_mod_cast hs
  have hp0 := (U.Big.e_pos hn).trans_le hp
  have hq0 := (U.Big.e_pos hn).trans_le hq
  have hw : 0 ≤ weight p q * bonus p q b := by
    unfold weight bonus
    split_ifs <;> positivity
  unfold Top at hc
  apply lt_abs.mpr
  left
  linarith only [not_le.mp hc,mul_le_mul_of_nonneg_right hn' hw,
    mul_nonneg (by positivity : 0 ≤ (n:ℝ)^6) hw]

theorem goodAt_prob (hn : 2^320 ≤ n) (hr : n ≤ 3*(r+1)) (hr' : 3*r ≤ 2*n)
    (hp : eta n ≤ p) (hq : eta n ≤ q) (μ : Cube n → Law X) (A : Cube n → X → Prop)
    (hp' : ∀ v ∈ lev n r, (μ v).prob (A v) = p)
    (hq' : ∀ v ∈ lev n (r+1), (μ v).prob (A v) = q)
    (x : Cube n) :
    (joint μ).prob (fun c => ¬ GoodAt r p q (univ.filter fun v => A v (c v)) x) ≤
      ((n:ℝ)^3 + 33*n)/(n:ℝ)^200 := by
  let S := fun c : Cube n → X => univ.filter fun v => A v (c v)
  let B := fun z c => Bottom r p q (S c) z
  let C := fun w c => ∀ j b, Top r p q (S c) w j b
  have hb := prob_all (joint μ) (quadsAt r x) B fun z _ =>
    bottom_prob hn hr hr' hp hq μ A hp' hq' z
  have ht : ∀ w ∈ carriersAt r x, (joint μ).prob (fun c => ¬ C w c) ≤
      33 * (1/(n:ℝ)^200) := by
    intro w _
    have hh := prob_univ (joint μ) (fun j c => ∀ b, Top r p q (S c) w j b)
      (fun j => prob_univ (joint μ) (fun b c => Top r p q (S c) w j b)
        (top_prob hn hp hq μ A hp' hq' w j))
    simp only [Step,Fintype.card_fin,Nat.cast_ofNat,← mul_assoc] at hh
    convert hh using 1
    ring
  have hc := prob_all (joint μ) (carriersAt r x) C ht
  apply le_trans _ (show (↑(quadsAt r x).card:ℝ) * (1/(n:ℝ)^200) +
      (↑(carriersAt r x).card:ℝ) * (33*(1/(n:ℝ)^200)) ≤ _ from ?_)
  · apply le_trans _ (add_le_add hb hc)
    apply le_trans _ (Law.prob_union _ _ _)
    exact Law.prob_le _ fun c h => not_and_or.mp h
  · have hq' : ((quadsAt r x).card:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast quadsAt_card r x
    have hc' : ((carriersAt r x).card:ℝ) ≤ n := by exact_mod_cast carriersAt_card r x
    apply (add_le_add (mul_le_mul_of_nonneg_right hq' (by positivity))
      (mul_le_mul_of_nonneg_right hc' (by positivity))).trans
    exact le_of_eq (by ring)

end
end Furedi.Det
