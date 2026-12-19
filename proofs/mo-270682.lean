import OMAStatements.S_mo_270682
import Mathlib

namespace OMA.MO270682

open OMA.S_mo_270682

open OMA.S_mo_270682

theorem main' : 
    ∀ (R : Type) [CommRing R] (φ : PowerSeries R),
    IsUnit φ ↔ IsUnit (PowerSeries.constantCoeff φ)
    := by
  intro R _ φ
  exact PowerSeries.isUnit_iff_constantCoeff

end OMA.MO270682

theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  exact OMA.MO270682.main'
