import OMAStatements.S_mo_279339
import Mathlib

namespace OMA.MO279339

open OMA.S_mo_279339

open OMA.S_mo_279339

theorem main' : 
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H),
    |inner ℝ x y| ≤ ‖x‖ * ‖y‖
    := by
  intro H _ _ x y
  exact abs_real_inner_le_norm x y

end OMA.MO279339

theorem OMA.solution : type_of% @OMA.S_mo_279339.main := by
  exact OMA.MO279339.main'
