import OMAStatements.S_mo_132441
import Mathlib

namespace OMA.MO132441

open OMA.S_mo_132441

open OMA.S_mo_132441

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    CompleteSpace (E →L[ℝ] ℝ) ∧ ∀ (f : E →L[ℝ] ℝ) (x : E), ‖f x‖ ≤ ‖f‖ * ‖x‖
    := by
  intro E _ _
  exact ⟨inferInstance, fun f x => f.le_opNorm x⟩

end OMA.MO132441

theorem OMA.solution : type_of% @OMA.S_mo_132441.main := by
  exact OMA.MO132441.main'
