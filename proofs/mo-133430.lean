import OMAStatements.S_mo_133430
import Mathlib

namespace OMA.MO133430

open OMA.S_mo_133430

open OMA.S_mo_133430

theorem main' : 
    ∀ (V : Type) (G : SimpleGraph V), G.IsTree → G.Connected ∧ G.IsAcyclic
    := by
  intro V G h
  exact ⟨h.1, h.2⟩

end OMA.MO133430

theorem OMA.solution : type_of% @OMA.S_mo_133430.main := by
  exact OMA.MO133430.main'
