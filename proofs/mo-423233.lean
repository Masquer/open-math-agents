import OMAStatements.S_mo_423233
import Mathlib

namespace OMA.MO423233

open OMA.S_mo_423233

open OMA.S_mo_423233

theorem main' : 
    ∀ {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
      [Module.FinitePresentation R M],
      Module.Flat R M ↔ Module.Free R M
    := by
  intro R M _ _ _ _ _
  constructor
  · intro h
    exact Module.free_of_flat_of_isLocalRing
  · intro h
    exact inferInstance

end OMA.MO423233

theorem OMA.solution : type_of% @OMA.S_mo_423233.main := by
  exact OMA.MO423233.main'
