import OMAStatements.S_mo_153544
import Mathlib

namespace OMA.MO153544

open OMA.S_mo_153544

open OMA.S_mo_153544

theorem main' : 
    ∀ (R : Type) [CommRing R], IsNoetherianRing R ↔ ∀ I : Ideal R, I.FG
    := by
  intro R _
  exact isNoetherianRing_iff_ideal_fg R

end OMA.MO153544

theorem OMA.solution : type_of% @OMA.S_mo_153544.main := by
  exact OMA.MO153544.main'
