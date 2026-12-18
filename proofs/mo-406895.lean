import OMAStatements.S_mo_406895
import Mathlib

namespace OMA.MO406895

open OMA.S_mo_406895

open OMA.S_mo_406895

theorem main' : 
    ∀ (X : Type) [MetricSpace X] (e f : X ≃ᵢ X) (x y : X),
    dist (e x) (e y) = dist x y ∧ dist ((e.trans f) x) ((e.trans f) y) = dist x y ∧
      e.symm (e x) = x
    := by
  intro X _ e f x y
  exact ⟨e.dist_eq x y, (e.trans f).dist_eq x y, e.symm_apply_apply x⟩

end OMA.MO406895

theorem OMA.solution : type_of% @OMA.S_mo_406895.main := by
  exact OMA.MO406895.main'
