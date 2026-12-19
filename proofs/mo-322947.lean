import OMAStatements.S_mo_322947
import Mathlib

namespace OMA.MO322947

open OMA.S_mo_322947

open OMA.S_mo_322947

theorem main' : 
    ∀ (X : Type) [MetricSpace X] (e : X ≃ᵢ X) (x : X),
    e.symm (e x) = x ∧ dist (e x) (e.symm x) ≤ dist (e x) x + dist x (e.symm x)
    := by
  intro X _ e x
  exact ⟨e.symm_apply_apply x, dist_triangle _ _ _⟩

end OMA.MO322947

theorem OMA.solution : type_of% @OMA.S_mo_322947.main := by
  exact OMA.MO322947.main'
