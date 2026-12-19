import OMAStatements.S_mo_249885
import Mathlib

namespace OMA.MO249885

open OMA.S_mo_249885

open OMA.S_mo_249885

theorem main' : 
    (∀ (α : Type) (f : Filter α), f.NeBot → ∃ u : Ultrafilter α, (u : Filter α) ≤ f) ∧
      (∀ (α : Type) (u : Ultrafilter α) (s t : Set α), s ∪ t ∈ u ↔ s ∈ u ∨ t ∈ u)
    := by
  refine ⟨fun α f h => ?_, fun α u s t => ?_⟩
  · exact Ultrafilter.exists_le f
  · exact Ultrafilter.union_mem_iff

end OMA.MO249885

theorem OMA.solution : type_of% @OMA.S_mo_249885.main := by
  exact OMA.MO249885.main'
