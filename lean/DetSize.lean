import DetShape

/-!
# Counting the free coordinates
There are at most n³ pairs of proxies at a fixed lower endpoint.
For each admissible pair a four-coordinate off-diagonal product
supplies at least (n/4)⁴ different routes.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical
noncomputable section

variable {n r : ℕ} {x y a b : Cube n} {z : Quad n}

theorem new_coord (h : (x,y) ∈ edges n r) : ∃ e ∉ x, insert e x = y := by
  obtain ⟨hx,hy,hs⟩ := mem_edges.mp h
  exact exists_eq_insert_iff.mpr ⟨hs,by omega⟩

theorem good_coords (h : GoodQuad r ((x,y),(a,b))) :
    ∃ e f g : Fin n, e ∉ x ∧ f ∉ x ∧ e ≠ f ∧ g ∈ x ∧
      insert e x = y ∧ insert f x = a ∧ y.erase g = b := by
  obtain ⟨hxy,ha,hb,hay,hbx⟩ := h
  obtain ⟨e,he,hy⟩ := new_coord hxy
  obtain ⟨hx,hy',_⟩ := mem_edges.mp hxy
  simp only [upper, lower, mem_filter, in_lev] at ha hb
  obtain ⟨f,hf,hfa⟩ := exists_eq_insert_iff.mpr (And.intro ha.2 (hx ▸ ha.1.symm))
  obtain ⟨g,hg,hgb⟩ := exists_eq_insert_iff.mpr (And.intro hb.2 (hb.1 ▸ hy'.symm))
  have hef : e ≠ f := fun h => hay (hfa.symm.trans (h ▸ hy))
  have hgy : g ∈ y := hgb ▸ mem_insert_self _ _
  have hegy : y.erase g = b := by rw [← hgb, erase_insert hg]
  have hge : g ≠ e := by
    rintro rfl
    apply hbx
    rw [← hegy, ← hy, erase_insert he]
  rw [← hy] at hgy
  exact ⟨e,f,g,he,hf,hef,mem_of_mem_insert_of_ne hgy hge,hy,hfa,hegy⟩

theorem quadsAt_card (r : ℕ) (x : Cube n) : (quadsAt r x).card ≤ n^3 := by
  let f := fun t : Fin n × Fin n × Fin n =>
    ((x,insert t.1 x), (insert t.2.1 x,(insert t.1 x).erase t.2.2))
  have h : Set.SurjOn f ↑(univ : Finset (Fin n × Fin n × Fin n)) ↑(quadsAt r x) := by
    rintro ⟨⟨x',y⟩,a,b⟩ hz
    obtain ⟨_,hg,hx⟩ := mem_filter.mp hz
    change x' = x at hx
    subst x'
    obtain ⟨e,l,g,_,_,_,_,hy,ha,hb⟩ := good_coords hg
    exact ⟨(e,l,g), mem_univ _, by simp only [f,hy,ha,hb]⟩
  apply (card_le_card_of_surjOn f h).trans
  simp [pow_succ, mul_assoc]

theorem carriersAt_card (r : ℕ) (x : Cube n) : (carriersAt r x).card ≤ n := by
  have h : Set.SurjOn (fun e => (x,insert e x)) ↑(univ : Finset (Fin n)) ↑(carriersAt r x) := by
    rintro ⟨x',y⟩ hw
    obtain ⟨he,hx⟩ := mem_filter.mp hw
    change x' = x at hx
    subst x'
    obtain ⟨e,_,rfl⟩ := new_coord he
    exact ⟨e,mem_univ _,rfl⟩
  simpa using card_le_card_of_surjOn _ h

private theorem letters_inj {i h u v g e f : Fin n}
    (hi : i ∈ x) (hu : u ∈ x) (hg : g ∈ x)
    (hh : h ∉ x) (hv : v ∉ x) (he : e ∉ x) (hf : f ∉ x)
    (hiu : i ≠ u) (hig : i ≠ g) (hug : u ≠ g)
    (hhv : h ≠ v) (hhe : h ≠ e) (hhf : h ≠ f)
    (hve : v ≠ e) (hvf : v ≠ f) (hef : e ≠ f) :
    Function.Injective ![i,h,u,v,g,e,f] := by
  have sep {a b : Fin n} (ha : a ∈ x) (hb : b ∉ x) : a ≠ b := by
    intro e
    exact hb (e ▸ ha)
  simp [Function.Injective, Fin.forall_fin_succ, hiu,hig,hug,hhv,hhe,hhf,hve,hvf,hef,
    hiu.symm,hig.symm,hug.symm,hhv.symm,hhe.symm,hhf.symm,hve.symm,hvf.symm,hef.symm,
    sep hi hh, sep hi hv, sep hi he, sep hi hf, sep hu hh, sep hu hv, sep hu he, sep hu hf,
    sep hg hh, sep hg hv, sep hg he, sep hg hf,
    (sep hi hh).symm, (sep hi hv).symm, (sep hi he).symm, (sep hi hf).symm,
    (sep hu hh).symm, (sep hu hv).symm, (sep hu he).symm, (sep hu hf).symm,
    (sep hg hh).symm, (sep hg hv).symm, (sep hg he).symm, (sep hg hf).symm]

private theorem fill_coords {i h u v g e f : Fin n}
    (hx : x.card = r) (he : e ∉ x) (hf : f ∉ x) (hef : e ≠ f) (hg : g ∈ x)
    (hiu : (i,u) ∈ (x.erase g).offDiag)
    (hhv : (h,v) ∈ ((xᶜ.erase e).erase f).offDiag) :
    ∃ d ∈ bottomSet r ((x, insert e x), (insert f x, (insert e x).erase g)),
      ((d.2 0,d.2 2),(d.2 1,d.2 3)) = ((i,u),(h,v)) := by
  simp only [mem_offDiag, mem_erase, mem_compl] at hiu hhv
  obtain ⟨⟨hig,hi⟩,⟨hug,hu⟩,hiu⟩ := hiu
  obtain ⟨⟨hhf,hhe,hh⟩,⟨hvf,hve,hv⟩,hhv⟩ := hhv
  let c : Letter ↪ Fin n := ⟨![i,h,u,v,g,e,f],
    letters_inj hi hu hg hh hv he hf hiu hig hug hhv hhe hhf hve hvf hef⟩
  let d : Path n := (x \ {i,u,g}, c)
  have sub : ({i,u,g} : Cube n) ⊆ x := insert_subset hi (insert_subset hu (singleton_subset_iff.mpr hg))
  have hs : ({i,u,g} : Cube n).card = 3 := by simp [hiu,hig,hug]
  have hd : d ∈ paths n r := by
    rw [mem_paths]
    constructor
    · change (x \ {i,u,g}).card + 3 = r
      simpa only [hs,hx] using card_sdiff_add_card_eq_card sub
    · simp [d,c,Letter,Fin.forall_fin_succ,mem_sdiff,hh,hv,he,hf]
  have hx' : loc d 13 = x := by
    change (x \ {i,u,g}) ∪ (map c {0,2,4}) = x
    rw [map_insert,map_insert,map_singleton]
    exact sdiff_union_of_subset sub
  have hy : loc d 12 = insert e x := by
    have eq : mask 12 = insert 5 (mask 13) := by decide
    rw [loc,eq,map_insert,union_insert]
    change insert e (loc d 13) = _
    rw [hx']
  have ha : loc d 0 = insert f x := by
    have eq : mask 0 = insert 6 (mask 13) := by decide
    rw [loc,eq,map_insert,union_insert]
    change insert f (loc d 13) = _
    rw [hx']
  have hb : loc d 11 = (insert e x).erase g := by
    have eq : mask 12 = insert 4 (mask 11) := by decide
    have hg' : g ∉ loc d 11 := by
      change d.2 4 ∉ loc d 11
      rw [loc_mem hd]
      decide
    conv_rhs => rw [← hy,loc,eq,map_insert,union_insert]
    exact (erase_insert hg').symm
  exact ⟨d, mem_filter.mpr ⟨hd, by simp only [ends,hx',hy,ha,hb]⟩,rfl⟩

private theorem two_choices (s : Cube n) (h : n+4 ≤ 4*s.card) :
    (n:ℝ)^2/16 ≤ (s.offDiag.card : ℝ) := by
  have hc : s.offDiag.card = s.card * (s.card-1) := by
    rw [offDiag_card, Nat.mul_sub, Nat.mul_one]
  have h1 : (n:ℝ) ≤ 4 * (s.card:ℝ) := by exact_mod_cast (by omega : n ≤ 4*s.card)
  have h2 : (n:ℝ) ≤ 4 * ((s.card-1:ℕ):ℝ) := by
    exact_mod_cast (by omega : n ≤ 4*(s.card-1))
  rw [hc,Nat.cast_mul]
  nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg n) (by positivity)]

theorem bottom_card_lower (hn : 48 ≤ n) (hr : n ≤ 3*(r+1)) (hr' : 3*r ≤ 2*n)
    (hz : GoodQuad r z) : (n:ℝ)^4/2^8 ≤ ((bottomSet r z).card:ℝ) := by
  rcases z with ⟨⟨x,y⟩,a,b⟩
  obtain ⟨e,f,g,he,hf,hef,hg,hy,ha,hb⟩ := good_coords hz
  have hx : x.card = r := (mem_edges.mp hz.1).1
  subst y a b
  let left := x.erase g
  let right := (xᶜ.erase e).erase f
  let pick := fun d : Path n => ((d.2 0,d.2 2),(d.2 1,d.2 3))
  have hsur : Set.SurjOn pick
      ↑(bottomSet r ((x,insert e x),(insert f x,(insert e x).erase g)))
      ↑(left.offDiag ×ˢ right.offDiag) := by
    rintro ⟨⟨i,u⟩,h,v⟩ ha
    obtain ⟨hl,hr⟩ := mem_product.mp ha
    exact fill_coords hx he hf hef hg hl hr
  have hc := card_le_card_of_surjOn pick hsur
  rw [card_product] at hc
  have hl : n+4 ≤ 4*left.card := by
    rw [show left = x.erase g by rfl,card_erase_of_mem hg,hx]
    omega
  have hu : n+4 ≤ 4*right.card := by
    have hfe : f ∈ xᶜ.erase e := mem_erase.mpr ⟨hef.symm, mem_compl.mpr hf⟩
    rw [show right = (xᶜ.erase e).erase f by rfl,card_erase_of_mem hfe,
      card_erase_of_mem (mem_compl.mpr he),card_compl,Fintype.card_fin,hx]
    omega
  calc
    _ = ((n:ℝ)^2/16) * ((n:ℝ)^2/16) := by ring
    _ ≤ (left.offDiag.card:ℝ) * (right.offDiag.card:ℝ) :=
      mul_le_mul (two_choices _ hl) (two_choices _ hu) (by positivity) (by positivity)
    _ ≤ _ := by exact_mod_cast hc

end
end Furedi.Det
