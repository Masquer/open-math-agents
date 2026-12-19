import OMAStatements.S_mo_448374
import Mathlib

namespace OMA.MO448374

open OMA.S_mo_448374

open OMA.S_mo_448374

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (s : Set X),
    IsClosed s → IsCompact s
    := by
  intro X _ _ s hs
  exact hs.isCompact

end OMA.MO448374

theorem OMA.solution : type_of% @OMA.S_mo_448374.main := by
  exact OMA.MO448374.main'
