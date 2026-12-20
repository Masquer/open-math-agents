import OMAStatements.S_mo_237664
import Mathlib

namespace OMA.MO237664

open OMA.S_mo_237664

open OMA.S_mo_237664

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (s : Set X),
    IsCompact s → IsClosed s
    := by
  intro X _ _ s hs
  exact hs.isClosed

end OMA.MO237664

theorem OMA.solution : type_of% @OMA.S_mo_237664.main := by
  exact OMA.MO237664.main'
