import OMAStatements.S_mo_230929
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_230929.main := by
  intro R _ f
  simp only [derivative_add, derivative_mul, derivative_X]
  ring
