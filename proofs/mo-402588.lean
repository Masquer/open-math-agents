import OMAStatements.S_mo_402588
import Mathlib

namespace OMA.MO402588

open OMA.S_mo_402588

open OMA.S_mo_402588

theorem main' : 
    ∀ {G A : Type*} [TopologicalSpace G] [CompactSpace G] (a : G × G → A),
      IsLocallyConstant a → (Set.range a).Finite
    := by
  intro G A _ _ a ha
  exact ha.range_finite

end OMA.MO402588

theorem OMA.solution : type_of% @OMA.S_mo_402588.main := by
  exact OMA.MO402588.main'
