import RndCube

/-! A rooted event tests a chosen block (or the entire layer) on either
side of a pair. Its independent bad probability is bounded by safe_prob. -/
namespace Furedi.Rnd
open Finset TestRounding BooleanExtensions
open scoped Classical
noncomputable section
variable {n k r : ℕ} {a : ℕ → ℕ → ℕ}

abbrev Paint (n k : ℕ) := Cube n → Fin (k+1)

def accepts (t : Tint k) (d : Fin (k+1)) : Prop :=
  match t with
  | none => True
  | some i => d = i

def fraction (n : ℕ) (a : ℕ → ℕ → ℕ) (j : ℕ) (t : Tint k) : ℝ :=
  match t with
  | none => 1
  | some d => (a j d.val:ℝ) / n.choose j

def observes (r : ℕ) (t u : Tint k) (x : Cube n) (d : Fin (k+1)) : Prop :=
  (x.card = r ∧ accepts t d) ∨ (x.card = r+1 ∧ accepts u d)

def selected (r : ℕ) (t u : Tint k) (c : Paint n k) :=
  univ.filter fun v => observes r t u v (c v)

def bad (a : ℕ → ℕ → ℕ) (z : Test n k) (c : Paint n k) : Prop :=
  let r := z.2.1.val
  let t := z.2.2.1
  let u := z.2.2.2
  let p := fraction n a r t
  let q := fraction n a (r+1) u
  Central n r ∧ eta n ≤ p ∧ eta n ≤ q ∧ ¬ Safe r p q (selected r t u c) z.1

theorem law_accepts (hn : U.Big n) (D : Layout n k a) (x : Cube n) (t : Tint k) :
    ((cubeScheme hn D).paint x).prob (accepts t) = fraction n a x.card t := by
  cases t with
  | none => simp [Law.prob,accepts,fraction]
  | some d =>
    have h : ((cubeScheme hn D).paint x).prob (accepts (some d)) =
        ((cubeScheme hn D).paint x).w d := by
      unfold Law.prob Law.avg
      rw [sum_eq_single d]
      · simp [accepts]
      · intro i _ hi
        simp [accepts,hi]
      · simp
    rw [h,Scheme.paint_w]
    simp [cubeScheme,fraction]

theorem observes_left (hn : U.Big n) (D : Layout n k a) (r : ℕ) (t u : Tint k) :
    ∀ x ∈ lev n r, ((cubeScheme hn D).paint x).prob (observes r t u x) = fraction n a r t := by
  intro x hx
  have e := in_lev.mp hx
  have h : observes r t u x = accepts t := by funext d; simp [observes,e]
  rw [h,law_accepts,e]

theorem observes_right (hn : U.Big n) (D : Layout n k a) (r : ℕ) (t u : Tint k) :
    ∀ x ∈ lev n (r+1), ((cubeScheme hn D).paint x).prob (observes r t u x) =
      fraction n a (r+1) u := by
  intro x hx
  have e := in_lev.mp hx
  have h : observes r t u x = accepts u := by funext d; simp [observes,e]
  rw [h,law_accepts,e]

theorem bad_local (a : ℕ → ℕ → ℕ) (z : Test n k) : Local (footprint z) (bad a z) := by
  obtain ⟨x,r,t,u⟩ := z
  intro c d eq
  have h : ∀ v ∈ ball x 7, v ∈ selected r.val t u c ↔ v ∈ selected r.val t u d := by
    intro v hv
    simp only [selected,mem_filter,eq v hv]
  simp only [bad,safe_congr (r := r.val) h]

theorem bad_prob (hn : U.Big n) (D : Layout n k a) (z : Test n k) :
    (joint (cubeScheme hn D).paint).prob (bad a z) ≤ 1/(n:ℝ)^180 := by
  obtain ⟨x,r,t,u⟩ := z
  let μ := (cubeScheme hn D).paint
  by_cases ok : Central n r.val ∧ eta n ≤ fraction n a r.val t ∧ eta n ≤ fraction n a (r.val+1) u
  · exact ((joint μ).prob_le (fun c (h : bad a (x,r,t,u) c) => h.2.2.2)).trans
      (safe_prob μ (observes r.val t u) hn ok.1 ok.2.1 ok.2.2
        (observes_left hn D r.val t u) (observes_right hn D r.val t u) x)
  · have h : ∀ c, ¬bad a (x,r,t,u) c := fun _ hb => ok ⟨hb.1,hb.2.1,hb.2.2.1⟩
    simp only [Law.prob,h,↓reduceIte,Law.avg_const]
    positivity

theorem find_colours (hn : U.Big n) (lo : k ≤ n+1) (D : Layout n k a) :
    ∃ c : Paint n k, (cubeScheme hn D).Exact c ∧ ∀ z, ¬bad a z c :=
  (cubeScheme hn D).exact_paint hn (bad a) footprint (watches k) (bad_local a)
    covered (footprint_card hn) (watches_card hn lo) (bad_prob hn D)

end
end Furedi.Rnd
