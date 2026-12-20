import OMAStatements.S_mo_316910
import Mathlib

namespace OMA.MO316910

open OMA.S_mo_316910

open OMA.S_mo_316910

theorem main' : 
    ∀ (k G : Type) [Field k] [Group G] (V : FDRep k G) (g h : G),
    V.character (h * g * h⁻¹) = V.character g
    := by
  intro k G _ _ V g h
  exact V.char_conj g h

end OMA.MO316910

theorem OMA.solution : type_of% @OMA.S_mo_316910.main := by
  exact OMA.MO316910.main'
