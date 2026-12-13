import OMAStatements.S_mo_291031
import Mathlib

namespace OMA.MO291031

open OMA.S_mo_291031

open OMA.S_mo_291031

theorem main' : 
    ∀ (A : Type) [Ring A],
      IsSemisimpleRing A ↔
        ∀ (M : Type) [AddCommGroup M] [Module A M], IsSemisimpleModule A M
    := by
  intro A _
  constructor
  · intro h M _ _
    exact inferInstance
  · intro h
    exact h A

end OMA.MO291031

theorem OMA.solution : type_of% @OMA.S_mo_291031.main := by
  exact OMA.MO291031.main'
