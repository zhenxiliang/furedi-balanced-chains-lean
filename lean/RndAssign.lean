import RndEvent

/-! Assemble the exact cells from the common colouring. Both choices of a
full layer and of a nonempty cell are covered by the rooted test family. -/
namespace Furedi
open Finset TestRounding BooleanExtensions
open scoped Classical
noncomputable section
variable {n k r : ℕ} {a : ℕ → ℕ → ℕ}

namespace Rnd

def cell (c : Paint n k) (d j : ℕ) : Finset (Cube n) :=
  (lev n j).filter fun v => (c v).val = d

def zone (c : Paint n k) (j : ℕ) (t : Tint k) : Finset (Cube n) :=
  (lev n j).filter fun v => accepts t (c v)

@[simp] theorem mem_cell {c : Paint n k} {d j : ℕ} {v : Cube n} :
    v ∈ cell c d j ↔ v.card = j ∧ (c v).val = d := by simp [cell]

theorem zone_none (c : Paint n k) (j : ℕ) : zone c j none = lev n j := by
  simp [zone,accepts]

theorem zone_some (c : Paint n k) (j : ℕ) (d : Fin (k+1)) :
    zone c j (some d) = cell c d.val j := by
  ext v
  simp [zone,accepts,Fin.ext_iff]

theorem selected_eq (c : Paint n k) (r : ℕ) (t u : Tint k) :
    selected r t u c = zone c r t ∪ zone c (r+1) u := by
  ext v
  simp [selected,observes,zone]

theorem cell_size {hn : U.Big n} {D : Layout n k a} {c : Paint n k}
    (hc : (cubeScheme hn D).Exact c) (d : ℕ) (hd : d ≤ k) (j : ℕ) (hj : j ≤ n) :
    (cell c d j).card = a j d := by
  let e : Fin (k+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  let f : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have h := hc f e
  simp only [cubeScheme,layer_degree] at h
  refine Eq.trans ?_ h
  congr 1
  ext v
  simp [Fin.ext_iff,e,f]

theorem piece_tint {hn : U.Big n} {D : Layout n k a} {c : Paint n k}
    (hc : (cubeScheme hn D).Exact c) (hr : r ≤ n)
    {A : Finset (Cube n)} (h : Piece n k (cell c) r A) (ne : A.Nonempty) :
    ∃ t : Tint k, A = zone c r t ∧ ratio A r = fraction n a r t ∧
      eta n ≤ fraction n a r t := by
  have pos : 0 < (n.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  rcases h with h|⟨d,hd,h⟩
  · subst A
    refine ⟨none,(zone_none c r).symm,?_,?_⟩
    · rw [ratio,lev_card,div_self pos.ne']
      rfl
    · exact hn.e_le.trans (by simp only [fraction]; norm_num)
  · subst A
    let t : Fin (k+1) := ⟨d,Nat.lt_succ_of_le hd⟩
    have size := cell_size hc d hd r hr
    have hpos : 0 < a r d := (card_pos.mpr ne).trans_eq size
    refine ⟨some t,(zone_some c r t).symm,?_,?_⟩
    · rw [ratio,size]
      rfl
    · exact (le_div_iff₀ pos).mpr (D.dense r hr d hd hpos)

theorem all_safe {hn : U.Big n} {D : Layout n k a} {c : Paint n k}
    (hc : (cubeScheme hn D).Exact c) (ok : ∀ z, ¬bad a z c)
    (r : ℕ) (hr : Central n r) (A B : Finset (Cube n))
    (hA : Piece n k (cell c) r A) (hB : Piece n k (cell c) (r+1) B)
    (neA : A.Nonempty) (neB : B.Nonempty) (x : Cube n) :
    Safe r (ratio A r) (ratio B (r+1)) (A ∪ B) x := by
  obtain ⟨t,ht,eqt,pt⟩ := piece_tint hc hr.lt.le hA neA
  obtain ⟨u,hu,equ,pu⟩ := piece_tint hc hr.lt hB neB
  rw [eqt,equ,ht,hu,←selected_eq]
  exact not_not.mp (fun e => ok (x,⟨r,hr.lt⟩,t,u) ⟨hr,pt,pu,e⟩)

end Rnd

/-- For every admissible schedule one exact assignment works simultaneously
for all neighbouring layers, all pairs of pieces, and all test vertices. -/
theorem assignment (hn : 2^320 ≤ n) (lo : k ≤ n+1) (D : Layout n k a) :
    Nonempty (Assignment n k a) := by
  obtain ⟨c,hc,ok⟩ := Rnd.find_colours hn lo D
  refine ⟨⟨Rnd.cell c,Rnd.cell_size hc,?_,?_,?_,Rnd.all_safe hc ok⟩⟩
  · intro d _ j _ v hv
    exact (Rnd.mem_cell.mp hv).1
  · intro d e _ _ j _ v hd he
    exact (Rnd.mem_cell.mp hd).2.symm.trans (Rnd.mem_cell.mp he).2
  · intro x
    exact ⟨(c x).val,Nat.le_of_lt_succ (c x).isLt,Rnd.mem_cell.mpr ⟨rfl,rfl⟩⟩

end
end Furedi
