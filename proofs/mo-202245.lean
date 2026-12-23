import OMAStatements.S_mo_202245
import Mathlib

namespace OMA.MO202245

open OMA.S_mo_202245

open OMA.S_mo_202245

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] [TotallyDisconnectedSpace X] (x : X),
    connectedComponent x = {x}
    := by
  intro X _ _ x
  exact connectedComponent_eq_singleton x

end OMA.MO202245

theorem OMA.solution : type_of% @OMA.S_mo_202245.main := by
  exact OMA.MO202245.main'
