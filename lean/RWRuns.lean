import RWDefs

/-! Basic interval facts on the rods, including the uniqueness of the
source interval of every marked endpoint. -/
namespace Furedi.Outer.Rewire
open Finset
open scoped Classical
noncomputable section

variable {R J : Type} {b : R → ℕ} {q : ℕ} {C : Cuts b q J}
    {x : Site b q} {j k : J} {u v : Part}

namespace Run

variable (s : Run b q)

@[simp] lemma point_rod (i : Fin s.len) : (s.point i).rod = s.rod := rfl

@[simp] lemma point_rank (i : Fin s.len) : (s.point i).rank = q - (s.depth + i.val) := rfl

@[simp] lemma depth_point (i : Fin s.len) : q - (s.point i).rank = s.depth + i.val := by
  rw [point_rank]
  have := s.fits
  omega

lemma point_injective : Function.Injective s.point := by
  intro i k e
  apply Fin.ext
  apply Nat.add_left_cancel (n := s.depth)
  rw [← depth_point,← depth_point,e]

@[simp] lemma length_word : s.word.length = s.len := List.length_ofFn

lemma nodup : s.word.Nodup := List.nodup_ofFn.mpr s.point_injective

lemma mem_point (i : Fin s.len) : s.point i ∈ s.word := List.mem_ofFn.mpr ⟨i,rfl⟩

lemma mem_first (h : 0 < s.len) : s.first h ∈ s.word := s.mem_point _

lemma mem_last (h : 0 < s.len) : s.last h ∈ s.word := s.mem_point _

lemma interval (h : x ∈ s.word) : x.rod = s.rod ∧ s.Contains (q - x.rank) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  rw [depth_point]
  exact ⟨rfl,Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩

lemma pos (h : x ∈ s.word) : 0 < s.len := by
  obtain ⟨i,_⟩ := List.mem_ofFn.mp h
  exact Nat.zero_lt_of_lt i.isLt

lemma from_first (h : x ∈ s.word) (hs : 0 < s.len) : Site.follows x (s.first hs) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  refine ⟨rfl,?_⟩
  simp only [first,point_rank]
  omega

lemma to_last (h : x ∈ s.word) (hs : 0 < s.len) : Site.follows (s.last hs) x := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  refine ⟨rfl,?_⟩
  simp only [last,point_rank]
  omega

lemma descending : s.word.Pairwise (fun x y => Site.follows y x) := by
  apply List.pairwise_ofFn.mpr
  intro i k h
  refine ⟨rfl,?_⟩
  rw [point_rank,point_rank]
  omega

lemma head_word (h : s.word ≠ []) (hs : 0 < s.len) :
    s.word.head h = s.first hs :=
  List.head_ofFn h

end Run

namespace Cuts

lemma front_pos (h : 0 < C.demand j) : 0 < (C.front j).len := by
  have := C.noBack j
  unfold demand at h
  omega

lemma split_front (h : C.split j) : 0 < (C.front j).len := by
  have := C.noBack j
  unfold split at h
  omega

lemma Packed.common [Fintype J] [Fintype R] (D : C.Packed)
    (h : x ∈ (C.run j u).word) (h' : x ∈ (C.run k v).word) : j = k ∧ u = v := by
  obtain ⟨hr,hd⟩ := (C.run j u).interval h
  obtain ⟨hr',hd'⟩ := (C.run k v).interval h'
  exact D.separate j k u v (hr.symm.trans hr') _ hd hd'

end Cuts

end
end Furedi.Outer.Rewire
