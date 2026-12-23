import OMAStatements.S_mo_159657
import Mathlib

namespace OMA.MO159657

open OMA.S_mo_159657

open OMA.S_mo_159657

theorem main' : 
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
    IsPrincipalIdealRing R ∧ IsNoetherianRing R
    := by
  intro R _ _ _
  exact ⟨inferInstance, inferInstance⟩

end OMA.MO159657

theorem OMA.solution : type_of% @OMA.S_mo_159657.main := by
  exact OMA.MO159657.main'
