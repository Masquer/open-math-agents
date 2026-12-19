import OMAStatements.S_mo_350709
import Mathlib

namespace OMA.MO350709

open OMA.S_mo_350709

open OMA.S_mo_350709

theorem main' : 
    ∀ (n : ℕ) (A P : Matrix (Fin n) (Fin n) ℝ),
    A.IsHermitian → P.IsHermitian → (P * A * P).IsHermitian
    := by
  intro n A P hA hP
  show (P * A * P).conjTranspose = P * A * P
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hP.eq, Matrix.mul_assoc]

end OMA.MO350709

theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  exact OMA.MO350709.main'
