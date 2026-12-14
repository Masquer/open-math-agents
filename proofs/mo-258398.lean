import OMAStatements.S_mo_258398
import Mathlib

namespace OMA.MO258398

open OMA.S_mo_258398

open OMA.S_mo_258398

theorem main' : ¬ (
    ∀ (X : Type) [TopologicalSpace X], RegularSpace X ↔ PrintedCondition X
   ) := by
  intro h
  have hpc : PrintedCondition Prop := by
    intro x U _ _
    exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Set.mem_univ x, Set.empty_inter _,
      Set.union_univ _⟩
  have hreg : RegularSpace Prop := (h Prop).mpr hpc
  have h1 : Specializes (True : Prop) False := by
    show nhds True ≤ nhds False
    rw [nhds_false]
    exact le_top
  have h2 : Specializes (False : Prop) True := h1.symm
  have h3 : nhds False ≤ nhds True := h2
  rw [nhds_false, nhds_true] at h3
  have h4 : ({True} : Set Prop) ∈ (⊤ : Filter Prop) := h3 (Filter.mem_pure.mpr rfl)
  have h5 : ({True} : Set Prop) = Set.univ := Filter.mem_top.mp h4
  have h6 : (False : Prop) ∈ ({True} : Set Prop) := by
    rw [h5]
    exact Set.mem_univ _
  have h7 : False = True := h6
  exact h7.mpr trivial

end OMA.MO258398

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258398.main) := by
  exact OMA.MO258398.main'
