import OMAStatements.S_mo_286210
import Mathlib

namespace OMA.MO286210

open OMA.S_mo_286210

open OMA.S_mo_286210

theorem main' : 
    ∀ (σ R : Type) [Finite σ] [CommRing R] [IsNoetherianRing R],
    IsNoetherianRing (MvPolynomial σ R)
    := by
  intro σ R _ _ _
  infer_instance

end OMA.MO286210

theorem OMA.solution : type_of% @OMA.S_mo_286210.main := by
  exact OMA.MO286210.main'
