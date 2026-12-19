import OMAStatements.S_mo_267757
import Mathlib

namespace OMA.MO267757

open OMA.S_mo_267757

open OMA.S_mo_267757

theorem main' : 
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    (∀ x y : E, ‖x + y‖ ≤ ‖x‖ + ‖y‖) ∧ (∀ (c : ℝ) (x : E), ‖c • x‖ = |c| * ‖x‖)
    := by
  intro E _ _
  exact ⟨norm_add_le, fun c x => by rw [norm_smul, Real.norm_eq_abs]⟩

end OMA.MO267757

theorem OMA.solution : type_of% @OMA.S_mo_267757.main := by
  exact OMA.MO267757.main'
