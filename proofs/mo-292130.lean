import OMAStatements.S_mo_292130
import Mathlib

namespace OMA.MO292130

open OMA.S_mo_292130

open OMA.S_mo_292130

theorem main' : 
    ∀ (R : Type) [CommRing R] [Ring.DimensionLEOne R] (p : Ideal R),
    p.IsPrime → p ≠ ⊥ → p.IsMaximal
    := by
  intro R _ _ p hp hne
  exact hp.isMaximal hne

end OMA.MO292130

theorem OMA.solution : type_of% @OMA.S_mo_292130.main := by
  exact OMA.MO292130.main'
