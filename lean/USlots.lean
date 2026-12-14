import UHall

/-! Collect the ranks of a position into a slot. A normalized shadow
bound transports the fraction of a tested subset to every later rank. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Cells
variable [Target]

variable {n k d e i j : ℕ} {a : ℕ → ℕ → ℕ} {g : ℕ → ℕ}
variable (B : Cells n k a)

def slot (d : ℕ) := (range (n+1)).biUnion (B.cell d)

omit [Target] in
lemma into (d : ℕ) (hi : i ≤ n) : B.cell d i ⊆ B.slot d := by
  intro x hx
  exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hx⟩

omit [Target] in
lemma mem_slot {x : Cube n} (hd : d ≤ k) (hx : x ∈ B.slot d) : x ∈ B.cell d x.card := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  rw [B.rank d hd i (Nat.le_of_lt_succ (mem_range.mp hi)) x h]
  exact h

omit [Target] in
lemma complete (x : Cube n) : ∃ d, d ≤ k ∧ x ∈ B.slot d := by
  obtain ⟨d,hd,hx⟩ := B.cover x
  exact ⟨d,hd,B.into d (by simpa using card_le_univ x) hx⟩

omit [Target] in
lemma unique (hd : d ≤ k) (he : e ≤ k) (x : Cube n) (hx : x ∈ B.slot d) (hy : x ∈ B.slot e) :
    d = e := B.sep d e hd he x.card (by simpa using card_le_univ x)
      x (B.mem_slot hd hx) (B.mem_slot he hy)

omit [Target] in
lemma disjoint (hd : d ≤ k) (he : e ≤ k) (hne : d ≠ e) : Disjoint (B.slot d) (B.slot e) :=
  disjoint_left.mpr fun x hx hy => hne (B.unique hd he x hx hy)

omit [Target] in
lemma rank_disjoint (hd : d ≤ k) :
    (↑(range (n+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (B.cell d) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro x hx hy
  exact hij ((B.rank d hd i (Nat.le_of_lt_succ (mem_range.mp hi)) _ hx).symm.trans
    (B.rank d hd j (Nat.le_of_lt_succ (mem_range.mp hj)) _ hy))

omit [Target] in
lemma card_slot (hd : d ≤ k) : (B.slot d).card = ∑ i ∈ range (n+1), a i d := by
  rw [slot,card_biUnion (B.rank_disjoint hd)]
  exact sum_congr rfl fun i hi => B.size d hd i (Nat.le_of_lt_succ (mem_range.mp hi))

lemma full (D : Diagram n k a g) (hd : d < k-1) : (B.slot d).card = M n :=
  (B.card_slot (by omega : d ≤ k)).trans (D.full _ hd)

def frac (d : ℕ) (T : Finset (Cube n)) (i : ℕ) : ℝ :=
  ((B.cell d i ∩ T).card : ℝ)/(a i d:ℝ)

omit [Target] in
lemma frac_nonneg (d : ℕ) (T : Finset (Cube n)) (i : ℕ) : 0 ≤ B.frac d T i := by
  unfold frac
  positivity

omit [Target] in
lemma frac_le (hd : d ≤ k) (T : Finset (Cube n)) (hi : i ≤ n) : B.frac d T i ≤ 1 := by
  unfold frac
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq (B.size d hd i hi))

omit [Target] in
lemma frac_zero (T : Finset (Cube n)) (h : ¬ (B.slot d ∩ T).Nonempty) (hi : i ≤ n) :
    B.frac d T i = 0 := by
  have he : B.cell d i ∩ T = ∅ := by
    ext x
    simp only [not_mem_empty,iff_false]
    intro hx
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    exact h ⟨x,mem_inter.mpr ⟨B.into d hi h1,h2⟩⟩
  simp [frac,he]

omit [Target] in
lemma mul_frac (hd : d ≤ k) (T : Finset (Cube n)) (hi : i ≤ n) :
    (a i d:ℝ)*B.frac d T i = (B.cell d i ∩ T).card := by
  by_cases hz : a i d = 0
  · have he : (B.cell d i ∩ T).card ≤ a i d :=
      (card_le_card inter_subset_left).trans_eq (B.size d hd i hi)
    rw [hz,show (B.cell d i ∩ T).card = 0 by omega]
    simp
  · unfold frac
    rw [mul_div_cancel₀ _ (by exact_mod_cast hz : (a i d:ℝ) ≠ 0)]

omit [Target] in
lemma sum_frac (hd : d ≤ k) (T : Finset (Cube n)) :
    (∑ i ∈ range (n+1), (a i d:ℝ)*B.frac d T i) = (B.slot d ∩ T).card := by
  have hh : (↑(range (n+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => B.cell d i ∩ T) := by
    intro i hi j hj hij
    exact Disjoint.mono inter_subset_left inter_subset_left (B.rank_disjoint hd hi hj hij)
  rw [slot,biUnion_inter,card_biUnion hh,Nat.cast_sum]
  exact sum_congr rfl fun i hi => B.mul_frac hd T (Nat.le_of_lt_succ (mem_range.mp hi))

def Reaches (d e : ℕ) (T V : Finset (Cube n)) :=
  ∀ x ∈ B.slot d, x ∈ T → ∀ y ∈ B.slot e, x ⊂ y → y ∈ V

omit [Target] in
lemma transport {T V : Finset (Cube n)} (hd : d ≤ k) (he : e ≤ k)
    (h : B.Reaches d e T V) (hij : i < j) (hj : j ≤ n) (b : ℕ) (hb : b ≤ a j e) :
    (b:ℝ)*B.frac d T i ≤ (b:ℝ)*B.frac e V j := by
  by_cases hz : a j e = 0
  · rw [show b=0 by omega]
    simp
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  by_cases hx : a i d = 0
  · have hh := B.frac_nonneg e V j
    simpa [frac,hx] using hh
  have hi : i ≤ n := by omega
  have hl := B.jump d e hd he i j hij hj (B.cell d i ∩ T) inter_subset_left
  have hs : (B.cell e j).filter (fun y => ∃ x ∈ B.cell d i ∩ T, x ⊂ y) ⊆ B.cell e j ∩ V := by
    intro y hy
    obtain ⟨h1,x,hx',hxy⟩ := mem_filter.mp hy
    obtain ⟨h2,h3⟩ := mem_inter.mp hx'
    exact mem_inter.mpr ⟨h1,h x (B.into d hi h2) h3 y (B.into e hj h1) hxy⟩
  have hc := hl.trans (Nat.mul_le_mul_left _ (card_le_card hs))
  rw [B.size _ he _ hj,B.size _ hd _ hi,Nat.mul_comm (a i d)] at hc
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hx : (0:ℝ) < a i d)
    (by exact_mod_cast Nat.pos_of_ne_zero hz : (0:ℝ) < a j e)).mpr
  exact_mod_cast hc

lemma pair (D : Diagram n k a g) (hd : d+1 < k-1) :
    Nonempty (U.Perfect (B.slot d) (B.slot (d+1)) (fun x y => x ⊂ y)) := by
  have hd' : d ≤ k := by omega
  have he : d+1 ≤ k := by omega
  apply U.Perfect.obtain_of_hall ((B.full D (by omega : d < k-1)).trans (B.full D hd).symm)
  intro T hT V hV
  have hr : B.Reaches d (d+1) T V := fun x _ hx => hV x hx
  have h := U.weighted (fun i => a i d) (fun i => a i (d+1)) (B.frac d T)
    (fun i => (a i (d+1):ℝ) * B.frac (d+1) V i) n 1 (D.before d hd)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (B.frac_nonneg _ _ _))
    (fun i j hij hj => B.transport hd' he hr hij hj _ le_rfl)
    (by norm_num) (fun i hi => B.frac_le hd' T hi)
  rw [B.sum_frac hd',B.sum_frac he,D.full d (by omega),D.full (d+1) hd,
    inter_eq_right.mpr hT,sub_self,zero_mul,add_zero] at h
  exact (Nat.cast_le.mp h).trans (card_le_card inter_subset_right)

end Furedi.Cells
