import OMAStatements.S_mo_158669
import Mathlib

namespace OMA.MO158669

open OMA.S_mo_158669

open OMA.S_mo_158669

theorem main' : 
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    ((Matrix.conjTranspose A) * A).IsHermitian ∧ (A * (Matrix.conjTranspose A)).IsHermitian
    := by
  intro n A
  exact ⟨Matrix.isHermitian_conjTranspose_mul_self A, Matrix.isHermitian_mul_conjTranspose_self A⟩

end OMA.MO158669

theorem OMA.solution : type_of% @OMA.S_mo_158669.main := by
  exact OMA.MO158669.main'
