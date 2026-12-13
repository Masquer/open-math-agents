import OMAStatements.S_mo_93151
import Mathlib

namespace OMA.MO93151

open OMA.S_mo_93151

open OMA.S_mo_93151

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (f : X → X),
      Continuous f →
      IsClosed {x : X | f x = x} ∧
      (CompactSpace X → IsCompact {x : X | f x = x}) ∧
      (CompactSpace X →
        (∀ x ∈ {x : X | f x = x}, ∃ U : Set X, IsOpen U ∧ U ∩ {x : X | f x = x} = {x}) →
        ({x : X | f x = x}).Finite)
    := by
  intro X _ _ f hf
  have hc : IsClosed {x : X | f x = x} := isClosed_eq hf continuous_id
  refine ⟨hc, fun _ => hc.isCompact, fun _ hiso => ?_⟩
  exact hc.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr hiso)

end OMA.MO93151

theorem OMA.solution : type_of% @OMA.S_mo_93151.main := by
  exact OMA.MO93151.main'
