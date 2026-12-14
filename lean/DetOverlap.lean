import DetRepeat
import UScale

/-!
# Weighted overlap bound
An old query costs at most the inverse of eta. For full repeats the four
free coordinates can be read from a single observed vertex.
-/
namespace Furedi.Det
open BooleanExtensions Finset
open scoped Classical
noncomputable section

variable {n r : ℕ} {d : Path n} {F : Finset (Path n)} {L K : Finset Letter}
  {T : Finset Slot} {a : Slot} {x : Cube n} {S : Finset (Cube n)}
  {ρ : Cube n → ℝ} {w : ℝ}

private theorem new_queries (hn : U.Big n) {Q : Finset (Cube n)} {k c : ℕ}
    (hl : ∀ v ∈ Q, eta n ≤ ρ v) (hm : ∏ v ∈ Q, ρ v = w)
    (hs : 12*(Q ∩ S).card + c ≤ 32*k) :
    (∏ v ∈ Q \ S, ρ v) * scale n ^ c ≤ w * (n:ℝ)^k := by
  have hz : 1 ≤ scale n := (by norm_num : (1:ℝ) ≤ 2^10).trans hn.root
  have hz' : 0 < scale n := lt_of_lt_of_le zero_lt_one hz
  have hnq (v) (hv : v ∈ Q) : 0 ≤ ρ v := hn.e_pos.le.trans (hl _ hv)
  have hp : 1 ≤ (∏ v ∈ Q ∩ S, ρ v) * (scale n ^ 12)^(Q ∩ S).card := by
    have hprod := prod_le_prod (s := Q ∩ S) (f := fun _ => (1:ℝ))
      (g := fun v => ρ v * scale n^12) (fun _ _ => zero_le_one)
      (fun v hv => (div_le_iff₀ (by positivity)).mp
        (show 1 / scale n^12 ≤ ρ v from hl _ (mem_inter.mp hv).1))
    simpa only [prod_const_one, prod_mul_distrib,prod_const] using hprod
  have hnew : 0 ≤ ∏ v ∈ Q \ S, ρ v := prod_nonneg fun v hv => hnq _ (mem_sdiff.mp hv).1
  have hold : (∏ v ∈ Q \ S, ρ v) * (∏ v ∈ Q ∩ S, ρ v) = w := by
    rw [← sdiff_inter_self_left Q S,prod_sdiff inter_subset_left,hm]
  have hw : 0 ≤ w := hm ▸ prod_nonneg hnq
  calc
    _ ≤ (∏ v ∈ Q \ S, ρ v) *
        ((∏ v ∈ Q ∩ S, ρ v) * (scale n^12)^(Q ∩ S).card) * scale n^c :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hnew hp) (by positivity)
    _ = w * scale n^(12*(Q ∩ S).card + c) := by
      rw [← mul_assoc,hold,pow_add,pow_mul,mul_assoc]
    _ ≤ w * scale n^(32*k) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hs) hw
    _ = w * (n:ℝ)^k := by rw [pow_mul, show scale n^32 = n from hn.root_pow]

private theorem pool_pow (x : Cube n) (hs : S.card ≤ 11*6400) {k : ℕ} (hk : k ≤ 6) :
    ((pool x S).card:ℝ)^k ≤ 2^120 := by
  have h : ((pool x S).card:ℝ) ≤ 2^20 := by exact_mod_cast pool_card x hs
  calc
    _ ≤ ((2:ℝ)^20)^k := pow_le_pow_left₀ (by positivity) h _
    _ ≤ ((2:ℝ)^20)^6 := pow_le_pow_right₀ (by norm_num) hk
    _ = 2^120 := by rw [← pow_mul]

private theorem group_bound (hn : U.Big n) (h : Fiber r F L a x T)
    (hs : S.card ≤ 11*6400) (hw : 0 ≤ w)
    (hl : ∀ d ∈ F, ∀ v ∈ query T d, eta n ≤ ρ v)
    (hm : ∀ d ∈ F, ∏ v ∈ query T d, ρ v = w)
    (hk : K ⊆ L) {G : Finset (Path n)} (hg : G ⊆ F)
    (ho : ∀ d ∈ G, ¬Disjoint (query T d) S)
    (he : ∀ d ∈ G, hit L x S d = K) :
    (∑ d ∈ G, (∏ v ∈ query T d \ S, ρ v) * scale n^8)
      ≤ 2^30 * ((n:ℝ)^L.card * w) := by
  have hkl := card_le_card hk
  let good (d : Path n) := 12*(query T d ∩ S).card+20 ≤ 32*K.card
  let light := G.filter good
  let heavy := G.filter fun d => ¬ good d
  have nn : (0:ℝ) < scale n := lt_of_lt_of_le (by norm_num : (0:ℝ)<2^10) hn.root
  have lowbound : (∑ d ∈ light, (∏ v ∈ query T d \ S, ρ v) * scale n^8)
      ≤ (n:ℝ)^L.card * w := by
    apply le_of_mul_le_mul_right _ (show 0 < (scale n)^12 by positivity)
    rw [sum_mul]
    have each (d) (hd : d ∈ light) :
        (∏ v ∈ query T d \ S, ρ v)*scale n^8*scale n^12 ≤ w*(n:ℝ)^K.card := by
      obtain ⟨p,q⟩ := mem_filter.mp hd
      rw [mul_assoc,←pow_add]
      exact new_queries hn (hl d (hg p)) (hm d (hg p)) q
    have count : (light.card:ℝ) ≤ ((pool x S).card:ℝ)^K.card * (n:ℝ)^(L.card-K.card) := by
      exact_mod_cast h.restricted (show light ⊆ F from (filter_subset _ _).trans hg)
        (fun d hd => he d (mem_filter.mp hd).1)
    have paid : ((pool x S).card:ℝ)^K.card ≤ (scale n)^12 :=
      (pool_pow x hs (hkl.trans h.dimension)).trans (by
        rw [show 120=10*12 by rfl,pow_mul]
        exact pow_le_pow_left₀ (by positivity) hn.root _)
    apply (sum_le_card_nsmul _ _ _ each).trans
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (count.trans (mul_le_mul_of_nonneg_right paid (by positivity))) (by positivity)).trans_eq ?_
    have e : (n:ℝ)^(L.card-K.card) * (n:ℝ)^K.card = (n:ℝ)^L.card := by
      rw [←pow_add,Nat.sub_add_cancel hkl]
    rw [←e]
    ring
  have b : (∑ d ∈ heavy, (∏ v ∈ query T d \ S, ρ v) * scale n^8) ≤
      2^29 * ((n:ℝ)^L.card * w) := by
    have hitall (d) (hd : d ∈ heavy) :
        L.card = 4 ∧ L ⊆ support L a 4 ∧ loc d 4 ∈ S := by
      obtain ⟨g,r⟩ := mem_filter.mp hd
      apply (h.full_or_save (hg g) (ho d g)).resolve_left
      rw [he d g]
      exact r
    have size : (heavy.card:ℝ) ≤ 2^29 := by
      exact_mod_cast h.repeat_count ((filter_subset _ _).trans hg) hitall hs
    have each (d) (hd : d ∈ heavy) :
        (∏ v ∈ query T d \ S, ρ v)*scale n^8 ≤ w*(n:ℝ)^L.card := by
      have hv := hg (mem_filter.mp hd).1
      apply new_queries hn (hl d hv) (hm d hv)
      have sz := card_le_card (inter_subset_left (s₁:=query T d) (s₂:=S))
      rw [query_card (h.valid hv)] at sz
      have := h.slack
      omega
    apply (sum_le_card_nsmul _ _ _ each).trans
    rw [nsmul_eq_mul,mul_comm w]
    exact mul_le_mul_of_nonneg_right size (by positivity)
  rw [←sum_filter_add_sum_filter_not G good]
  apply (add_le_add lowbound b).trans
  have p : 0 ≤ (n:ℝ)^L.card * w := by positivity
  linarith only [p]

theorem Fiber.overlap (hn : U.Big n) (h : Fiber r F L a x T)
    (hw : 0 ≤ w)
    (hl : ∀ d ∈ F, ∀ v ∈ query T d, eta n ≤ ρ v)
    (hm : ∀ d ∈ F, ∏ v ∈ query T d, ρ v = w)
    (S : Finset (Cube n)) (hs : S.card ≤ 11*6400) :
    (∑ d ∈ F with ¬Disjoint (query T d) S, ∏ v ∈ query T d \ S, ρ v)
      ≤ 2^36 * ((n:ℝ)^L.card * w) / scale n^8 := by
  have hz : 0 < scale n := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2^10) hn.root
  rw [le_div_iff₀ (by positivity),sum_mul]
  let G := F.filter fun d => ¬Disjoint (query T d) S
  have hm' : ∀ d ∈ G, hit L x S d ∈ L.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  rw [← sum_fiberwise_of_maps_to hm']
  apply (sum_le_card_nsmul _ _ (2^30 * ((n:ℝ)^L.card * w)) ?_).trans
  · rw [nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by
      have := h.dimension
      omega)) (by positivity)
  intro K hk
  apply group_bound hn h hs hw hl hm (mem_powerset.mp hk)
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · exact fun d hd => (mem_filter.mp (mem_filter.mp hd).1).2
  · exact fun d hd => (mem_filter.mp hd).2

end
end Furedi.Det

