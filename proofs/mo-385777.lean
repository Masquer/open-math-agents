import OMAStatements.S_mo_385777
import Mathlib

namespace OMA.MO385777

open OMA.S_mo_385777

open OMA.S_mo_385777

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (x : E), ‖f x‖ ≤ ‖f‖ * ‖x‖
    := by
  intro E _ _ f x
  exact f.le_opNorm x

end OMA.MO385777

theorem OMA.solution : type_of% @OMA.S_mo_385777.main := by
  exact OMA.MO385777.main'
