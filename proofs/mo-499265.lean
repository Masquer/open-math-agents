import OMAStatements.S_mo_499265
import Mathlib

namespace OMA.MO499265

open OMA.S_mo_499265

open OMA.S_mo_499265

theorem main' : 
    ∀ (R : Type) [CommRing R] (I : Ideal R), IsAdicComplete I R →
    IsPrecomplete I R ∧ IsHausdorff I R
    := by
  intro R _ I h
  exact ⟨h.toIsPrecomplete, h.toIsHausdorff⟩

end OMA.MO499265

theorem OMA.solution : type_of% @OMA.S_mo_499265.main := by
  exact OMA.MO499265.main'
