import OMAStatements.S_mo_427887
import Mathlib

namespace OMA.MO427887

open OMA.S_mo_427887

open OMA.S_mo_427887

theorem main' : 
    ∀ (d : ℕ) (v w : Fin d → ℝ),
    (Function.support (v + w)) ⊆ Function.support v ∪ Function.support w
    := by
  intro d v w
  exact Function.support_add v w

end OMA.MO427887

theorem OMA.solution : type_of% @OMA.S_mo_427887.main := by
  exact OMA.MO427887.main'
