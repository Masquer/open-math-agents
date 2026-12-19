import OMAStatements.S_mo_306032
import Mathlib

namespace OMA.MO306032

open OMA.S_mo_306032

open OMA.S_mo_306032

theorem main' : 
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    (A * B).det = A.det * B.det ∧ A.transpose.det = A.det ∧ (IsUnit A ↔ IsUnit A.det)
    := by
  intro n A B
  exact ⟨Matrix.det_mul A B, Matrix.det_transpose A, Matrix.isUnit_iff_isUnit_det A⟩

end OMA.MO306032

theorem OMA.solution : type_of% @OMA.S_mo_306032.main := by
  exact OMA.MO306032.main'
