import OMAStatements.S_mo_254001
import Mathlib

namespace OMA.MO254001

open OMA.S_mo_254001

open OMA.S_mo_254001

theorem main' : 
    ∀ (G : Type) [Group G] (H : Subgroup G), H.subtype.range = H
    := by
  intro G _ H
  exact H.range_subtype

end OMA.MO254001

theorem OMA.solution : type_of% @OMA.S_mo_254001.main := by
  exact OMA.MO254001.main'
