import OMAStatements.S_mo_126682
import Mathlib

namespace OMA.MO126682

open OMA.S_mo_126682

open OMA.S_mo_126682

theorem main' : 
    ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    CompleteSpace (X →L[ℝ] Y) ∧ ∀ (f : X →L[ℝ] Y) (x : X), ‖f x‖ ≤ ‖f‖ * ‖x‖
    := by
  intro X Y _ _ _ _ _
  exact ⟨inferInstance, fun f x => f.le_opNorm x⟩

end OMA.MO126682

theorem OMA.solution : type_of% @OMA.S_mo_126682.main := by
  exact OMA.MO126682.main'
