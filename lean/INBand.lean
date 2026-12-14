import INLinks

/-! Follow each label up the ladder. At each rank the active labels
occur once each and exhaust that rank. -/
open BooleanExtensions Finset
open scoped Classical
noncomputable section
namespace Furedi.Inner

variable {n q h m u r : ℕ} {A ι : Type*} {τ : A → ℕ} {rep : A → Cube n}
    {top : ↥(lev n q) ↪ A} {P : Pairs ι A} {long : Bool}
set_option maxHeartbeats 900000

namespace Ladder
variable (L : Ladder q m τ rep) {a b : A} {x y : Cube n}

def run (a : A) : ℕ → Cube n
  | 0 => ∅
  | u+1 => L.step u (if τ a + q = u then .inr a else .inl (run a u))

def input (a : A) (u : ℕ) : Cube n ⊕ A :=
  if τ a + q = u then .inr a else .inl (L.run a u)

lemma run_succ (a : A) (u : ℕ) : L.run a (u+1) = L.step u (L.input a u) := by
  rw [run,input]

lemma spec (ha : τ a + q < u) (hu : u ≤ m) :
    (L.run a u).card = u ∧ rep a ⊆ L.run a u := by
  induction u with
  | zero => omega
  | succ u ih =>
    have g := L.good u (mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [run]
    split
    · rename_i e
      exact g.next (.inr a) e
    obtain ⟨c,p⟩ := ih (by omega) (by omega)
    have b := g.next (.inl (L.run a u)) ⟨by omega,c⟩
    exact ⟨b.1,p.trans b.2⟩

lemma valid (ha : τ a + q < u+1) (hu : u < m) : Valid q τ u (L.input a u) := by
  rw [input]
  split
  · exact (by assumption : τ a + q = u)
  exact ⟨by omega,(L.spec (a:=a) (by omega) hu.le).1⟩

lemma next (ha : τ a + q < u) (hu : u < m) :
    L.run a u ⊆ L.run a (u+1) := by
  rw [run,if_neg ha.ne]
  exact ((L.good u (mem_Ico.mpr ⟨by omega,hu⟩)).next
    (.inl (L.run a u)) ⟨by omega,(L.spec ha hu.le).1⟩).2

lemma mono (ha : τ a + q < u) (hur : u ≤ r) (hr : r ≤ m) :
    L.run a u ⊆ L.run a r := by
  induction r, hur using Nat.le_induction with
  | base => exact Subset.rfl
  | succ r _ ih => exact (ih (by omega)).trans (L.next (by omega) (by omega))

lemma inj (ha : τ a + q < u) (hb : τ b + q < u) (hu : u ≤ m)
    (e : L.run a u = L.run b u) : a = b := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [run_succ,run_succ] at e
    have g := L.good u (mem_Ico.mpr ⟨by omega,by omega⟩)
    have eq := g.inj _ _ (L.valid ha (by omega)) (L.valid hb (by omega)) e
    unfold input at eq
    split_ifs at eq with h₁ h₂ h₂
    · exact Sum.inr.inj eq
    exact ih (by omega) (by omega) (by omega) (Sum.inl.inj eq)

lemma onto (hu : q < u) (hm : u ≤ m) (hx : x.card = u) :
    ∃ a, τ a + q < u ∧ L.run a u = x := by
  induction u generalizing x with
  | zero => omega
  | succ u ih =>
    obtain ⟨z,hz,e⟩ := (L.good u (mem_Ico.mpr ⟨by omega,by omega⟩)).onto x hx
    cases z with
    | inl y =>
      change q < u ∧ y.card = u at hz
      obtain ⟨a,ha,ea⟩ := ih hz.1 (by omega) hz.2
      exact ⟨a,by omega,by rw [run,if_neg ha.ne,ea,e]⟩
    | inr a =>
      change τ a + q = u at hz
      exact ⟨a,by omega,by rw [run,if_pos hz,e]⟩

def block (a : A) := (Ico (τ a+q+1) (m+1)).image (L.run a)

lemma mem_block : x ∈ L.block a ↔
    τ a + q < x.card ∧ x.card ≤ m ∧ L.run a x.card = x := by
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [mem_Ico] at hu
    rw [(L.spec (a:=a) (u:=u) (by omega) (by omega)).1]
    exact ⟨by omega,by omega,rfl⟩
  rintro ⟨ha,hm,he⟩
  exact mem_image.mpr ⟨x.card,mem_Ico.mpr ⟨by omega,by omega⟩,he⟩

lemma size (hq : q+h=m) (a : A) : (L.block a).card = h - τ a := by
  unfold block
  rw [card_image_of_injOn,Nat.card_Ico]
  · omega
  intro u hu r hr e
  rw [mem_coe,mem_Ico] at hu hr
  have c := congrArg Finset.card e
  rw [(L.spec (a:=a) (u:=u) (by omega) (by omega)).1,
    (L.spec (a:=a) (u:=r) (by omega) (by omega)).1] at c
  exact c

lemma above (a : A) (x : Cube n) (hx : x ∈ L.block a) : rep a ⊆ x := by
  obtain ⟨ha,hm,e⟩ := (L.mem_block).mp hx
  exact e ▸ (L.spec ha hm).2

lemma part : Decomp (fun x => q < x.card ∧ x.card ≤ m) L.block := by
  constructor
  · intro a x hx
    obtain ⟨ha,hm,_⟩ := (L.mem_block).mp hx
    exact ⟨by omega,hm⟩
  · intro x hx
    obtain ⟨a,ha,e⟩ := L.onto hx.1 hx.2 (rfl : x.card = x.card)
    exact ⟨a,(L.mem_block).mpr ⟨ha,hx.2,e⟩⟩
  · intro a b x hx hy
    obtain ⟨ha,hm,ea⟩ := (L.mem_block).mp hx
    obtain ⟨hb,_,eb⟩ := (L.mem_block).mp hy
    exact L.inj ha hb hm (ea.trans eb.symm)
  · intro a x y hx hy
    obtain ⟨ha,hm,ea⟩ := (L.mem_block).mp hx
    obtain ⟨hb,hn,eb⟩ := (L.mem_block).mp hy
    rcases le_total x.card y.card with h|h
    · exact .inl (by simpa only [ea,eb] using L.mono ha h hn)
    exact .inr (by simpa only [ea,eb] using L.mono hb h hm)

def ending (hq : q+h=m) (hh : 0<h) (ht : ∀ a, τ a < h) : A ≃ ↥(lev n m) :=
  let e (a) := (⟨L.run a m,in_lev.mpr (L.spec (a:=a) (by have := ht a;omega) le_rfl).1⟩ :
    ↥(lev n m))
  Equiv.ofBijective e (by
    constructor
    · intro a b eq
      exact L.inj (a:=a) (b:=b) (by have := ht a;omega) (by have := ht b;omega) le_rfl
        (congrArg Subtype.val eq)
    · intro x
      obtain ⟨a,_,he⟩ := L.onto (by omega : q < m) le_rfl (in_lev.mp x.property)
      exact ⟨a,Subtype.ext he⟩)

def band (hq : q+h=m) (hh : 0<h) (ht : ∀ a, τ a < h) : Band q h m τ rep where
  block := L.block
  part := L.part
  size := L.size hq
  above := L.above
  ending := L.ending hq hh ht
  ending_mem a := mem_image.mpr ⟨m,mem_Ico.mpr ⟨by have := ht a;omega,by omega⟩,rfl⟩

end Ladder

theorem make_band [Fintype A] (hq : q+h=m) (hh : 0<h) (ht : ∀ a, τ a < h)
    (htop : ∀ z, τ (top z) = 0) (hrep : ∀ z, rep (top z) = z.val)
    (steps : ∀ u ∈ Ico q m, Step τ rep top u) :
    Nonempty (Band q h m τ rep) := by
  obtain ⟨L⟩ := make_ladder htop hrep steps
  exact ⟨L.band hq hh ht⟩

end Furedi.Inner
