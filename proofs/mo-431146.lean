import OMAStatements.S_mo_431146
import Mathlib

namespace OMA.MO431146

open OMA.S_mo_431146

open OMA.S_mo_431146

theorem main' : 
    ∀ (X : Type) [TopologicalSpace X] [DiscreteTopology X],
      ExtremallyDisconnected (StoneCech X)
    := by
  intro X _ _
  exact CompactT2.Projective.extremallyDisconnected StoneCech.projective

end OMA.MO431146

theorem OMA.solution : type_of% @OMA.S_mo_431146.main := by
  exact OMA.MO431146.main'
