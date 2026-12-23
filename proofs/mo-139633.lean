import OMAStatements.S_mo_139633
import Mathlib

namespace OMA.MO139633

open OMA.S_mo_139633

open OMA.S_mo_139633

theorem main' : 
    ∀ a : Cardinal, a < 2 ^ a
    := by
  intro a
  exact Cardinal.cantor a

end OMA.MO139633

theorem OMA.solution : type_of% @OMA.S_mo_139633.main := by
  exact OMA.MO139633.main'
