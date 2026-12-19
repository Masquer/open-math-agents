import OMAStatements.S_mo_331734
import Mathlib

namespace OMA.MO331734

open OMA.S_mo_331734

open OMA.S_mo_331734

theorem main' : 
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (f : Polynomial k),
    Polynomial.derivative (f ^ p) = 0
    := by
  intro k _ p _ _ f
  rw [Polynomial.derivative_pow, CharP.cast_eq_zero k p, Polynomial.C_0, zero_mul, zero_mul]

end OMA.MO331734

theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  exact OMA.MO331734.main'
