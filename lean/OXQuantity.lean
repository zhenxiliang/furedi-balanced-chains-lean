import OXMask
import OXInput

namespace Furedi.Outer
open Finset BooleanExtensions TestRounding Concentration ExactFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {Ω R A ι : Type} [Fintype Ω] {μ : Law Ω} {n u a q h m r i j k : ℕ} {b : R → ℕ}

variable [Fintype R] [Fintype A] {τ : A → ℕ} {top : R ↪ A} {rep : A → Site b q}
    {P : Inner.Pairs ι A} {long : Bool}
namespace Tickets
variable (d : Tickets n m h b τ top rep) (M : Layout n q b μ)
include d

lemma limit : m=n/2 := by have := d.odd;omega

lemma valid_zone (hu : u∈Ico q m) : ShadowZone n u := by
  obtain ⟨l,r⟩ := mem_Ico.mp hu
  have e := d.limit
  have a := d.cut
  have f := d.low
  refine ⟨d.dim,by omega,by omega,?_⟩
  have k : 100*(n/2-u)^2 ≤ 49*n := (Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_left (show n/2-u ≤ h by omega) 2)).trans d.near
  have b : 100*((↑(n/2-u:ℕ):ℝ)^2) ≤ 49*(n:ℝ) := by exact_mod_cast k
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [b]

lemma rods : Fintype.card R = n.choose q := by
  let e : R ≃ Live b q :=
    ⟨fun i => ⟨i,d.inv.born i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (d.inv.count _ le_rfl)

lemma reserve_size (hu : u∈Ico q m) :
    n.choose u + Fintype.card ↥(reserve τ top q u) = n.choose (u+1) := by
  obtain ⟨l,r⟩ := mem_Ico.mp hu
  have d1 := d.cut
  rw [Fintype.card_coe]
  rcases l.eq_or_lt with a|a
  · subst u
    have eq : reserve τ top q q = (univ.filter fun i => τ i=0) \ univ.image top := by
      ext; simp [reserve]
    have sub : univ.image top ⊆ (univ.filter fun i => τ i=0) := by
      intro i m
      obtain ⟨v,_,rfl⟩ := mem_image.mp m
      simp [d.zero]
    rw [eq,add_comm,←d.rods,←card_univ,←card_image_of_injective _ top.injective,
      card_sdiff_add_card_eq_card sub,d.sizes _ d.depth]
    simp
  have s : reserve τ top q u = (univ.filter fun i => τ i=u-q) := by
    ext i
    simp only [reserve,mem_filter,mem_univ,true_and]
    refine ⟨fun p => by omega, fun p => ⟨by omega,?_⟩⟩
    intro t
    obtain ⟨v,_,rfl⟩ := mem_image.mp t
    rw [d.zero] at p
    omega
  rw [s,d.sizes _ (by omega),if_neg (by omega : u-q≠0),Nat.add_sub_of_le l,
    Nat.add_sub_of_le (Nat.choose_le_succ_of_lt_half_left (by have := d.limit;omega))]

def apex (o : Ω) : Row n q ≃ R :=
  (M.key q le_rfl o).trans
    ⟨Subtype.val,fun i => ⟨i,d.inv.born i⟩,fun _ => rfl,fun _ => rfl⟩

def lead (o : Ω) : Row n q ↪ A := (d.apex M o).toEmbedding.trans top

lemma head_position (o : Ω) (z : Row n q) : M.vertex o (rep (d.lead M o z)) = z.val := by
  change M.vertex o (rep (top (d.apex M o z))) = z.val
  rw [d.head]
  exact M.site_vertex o q le_rfl z

lemma extra (o : Ω) (u : ℕ) :
    Inner.extra τ (d.lead M o) u = reserve τ top q u := by
  unfold Inner.extra reserve
  have eq : univ.image (d.lead M o) = univ.image top := by
    ext a
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun p => by obtain ⟨x,rfl⟩ := p;exact ⟨d.apex M o x,rfl⟩,
      by rintro ⟨i,rfl⟩;obtain ⟨x,rfl⟩ := (d.apex M o).surjective i;exact ⟨x,rfl⟩⟩
  rw [eq]

end Tickets

end
end Furedi.Outer
