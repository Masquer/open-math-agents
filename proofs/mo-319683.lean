import OMAStatements.S_mo_319683
import Mathlib

namespace OMA.MO319683

open OMA.S_mo_319683

open OMA.S_mo_319683

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] E) (x : E), ‖e x‖ = ‖x‖
    := by
  intro E _ _ e x
  exact e.norm_map x

end OMA.MO319683

theorem OMA.solution : type_of% @OMA.S_mo_319683.main := by
  exact OMA.MO319683.main'
