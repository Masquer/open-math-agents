import OMAStatements.S_mo_446988
import Mathlib

namespace OMA.MO446988

open OMA.S_mo_446988

open OMA.S_mo_446988

theorem sub1 (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] (P x : G) :
    (fun y => P + y) '' connectedComponent x ⊆ connectedComponent (P + x) := by
  apply IsPreconnected.subset_connectedComponent
  · exact isPreconnected_connectedComponent.image _ (continuous_const_add P).continuousOn
  · exact ⟨x, mem_connectedComponent, rfl⟩

theorem key (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] (P x : G) :
    (fun y => P + y) '' connectedComponent x = connectedComponent (P + x) := by
  apply Set.Subset.antisymm (sub1 G P x)
  intro z hz
  have h1 : -P + z ∈ connectedComponent (-P + (P + x)) := sub1 G (-P) (P + x) ⟨z, hz, rfl⟩
  rw [neg_add_cancel_left] at h1
  exact ⟨-P + z, h1, by simp⟩

theorem main' : 
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] (P : G),
      ((fun x => P + x) '' connectedComponent (0 : G) = connectedComponent P) ∧
      (((fun x => P + x) '' connectedComponent (0 : G) = connectedComponent (0 : G)) ↔
        P ∈ connectedComponent (0 : G)) ∧
      ((∀ x : G, (fun y => P + y) '' connectedComponent x = connectedComponent x) ↔
        P ∈ connectedComponent (0 : G))
    := by
  intro G _ _ _ P
  have e0 := key G P 0
  rw [add_zero] at e0
  refine ⟨e0, ?_, ?_⟩
  · rw [e0]
    constructor
    · intro h
      rw [← h]
      exact mem_connectedComponent
    · intro h
      exact (connectedComponent_eq h).symm
  · constructor
    · intro h
      have h0 := h 0
      rw [e0] at h0
      rw [← h0]
      exact mem_connectedComponent
    · intro h x
      rw [key G P x]
      have h2 : x + P ∈ connectedComponent (x + 0) := sub1 G x 0 ⟨P, h, rfl⟩
      rw [add_zero, add_comm] at h2
      exact (connectedComponent_eq h2).symm

end OMA.MO446988

theorem OMA.solution : type_of% @OMA.S_mo_446988.main := by
  exact OMA.MO446988.main'
